/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiTcBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Post-Inductive Let/Proj/Iota/Quot/Eta/ProofIrrel Zero-Hyp — Shard 1b:
  Soundness of Symbolic LPI Checker (`SingleFile/UnivV2PostIndLpiTc`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev
.*Hyp`**):

Proves the complete soundness theorems **`v2PiLpiCheckDeclAt_sound`** and
**`v2PiLpiCheckDecl_sound`** for `UnivV2PostIndLpiTcBase.v2PiLpiCheckDecl`, covering `.letE`,
`.proj "ByteArray" 0`, `ByteArray.rec` / `Nat.rec` / `Eq.rec` $\iota$-reduction, `Quot.lift`,
`eta`, `proofIrrel`, symbolic `.natLit`/`.strLit`, and dual-level (`val1` / `val0`) checking.
-/

set_option autoImplicit false

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2PostIndLpiTc leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiTc

open Core.Spec
open Env.Decl Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open UnivKissatGEnvEnv (vNameByteArray)
open UnivV2All5ZeroHypDom (v2All5ZeroHypNameEq v2All5ZeroHypVNameEq)
open UnivV2All5ZeroHypIndSpec (v2All5ZeroHypNameEq_eq v2All5ZeroHypVNameEq_eq)
open UnivV2PostIndTc (v2PiVal v2PiNamesNodup v2PiIsSafeDef v2PiVLevelEq v2PiVLevelWfB
  v2PiLkLevelToVLevel v2PiLkLevelsToVLevels)
open UnivV2PostIndLitTc
open UnivV2PostIndLpiTcBase

/-! ## 1. Algebraic & Helper Lemmas -/

private theorem lpi_trNatLit_liftN (n d c : Nat) : (trNatLit n).liftN d c = trNatLit n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [trNatLit, vNatSucc, VExpr.liftN, ih]

private theorem lpi_trNatLit_inst (n : Nat) (a : VExpr) (k : Nat) :
    (trNatLit n).inst a k = trNatLit n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [trNatLit, vNatSucc, VExpr.inst, ih]

private theorem lpi_trNatLit_instL (n : Nat) (ls : List VLevel) :
    (trNatLit n).instL ls = trNatLit n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [trNatLit, vNatSucc, VExpr.instL, ih]

private theorem lpi_trStrLit_liftN (bs : List UInt8) (d c : Nat) :
    (trStrLit bs).liftN d c = trStrLit bs := by
  unfold trStrLit; dsimp only; simp only [VExpr.liftN]; congr 1
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih => simp [VExpr.liftN, lpi_trNatLit_liftN, ih]

private theorem lpi_trStrLit_inst (bs : List UInt8) (a : VExpr) (k : Nat) :
    (trStrLit bs).inst a k = trStrLit bs := by
  unfold trStrLit; dsimp only; simp only [VExpr.inst]; congr 1
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih => simp [VExpr.inst, lpi_trNatLit_inst, ih]

private theorem lpi_trStrLit_instL (bs : List UInt8) (ls : List VLevel) :
    (trStrLit bs).instL ls = trStrLit bs := by
  unfold trStrLit; dsimp only; simp only [VExpr.instL, List.map_nil]; congr 1
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => rfl
  | cons cp rest ih => simp [VExpr.instL, VLevel.inst, lpi_trNatLit_instL, ih]

private theorem lpi_liftN_toVExpr : ∀ (e : V2LitExpr) (d c : Nat),
    (e.liftN d c).toVExpr = e.toVExpr.liftN d c
  | .bvar i, d, c => by
    unfold V2LitExpr.liftN VExpr.liftN; by_cases h : c ≤ i <;> simp [h, V2LitExpr.toVExpr]
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f a, d, c => by
    simp [V2LitExpr.liftN, V2LitExpr.toVExpr, VExpr.liftN, lpi_liftN_toVExpr f, lpi_liftN_toVExpr a]
  | .lam t b, d, c => by
    simp [V2LitExpr.liftN, V2LitExpr.toVExpr, VExpr.liftN, lpi_liftN_toVExpr t, lpi_liftN_toVExpr b]
  | .forallE t b, d, c => by
    simp [V2LitExpr.liftN, V2LitExpr.toVExpr, VExpr.liftN, lpi_liftN_toVExpr t, lpi_liftN_toVExpr b]
  | .natLit n, d, c => (lpi_trNatLit_liftN n d c).symm
  | .strLit bs, d, c => (lpi_trStrLit_liftN bs d c).symm

private theorem lpi_inst_toVExpr : ∀ (e a : V2LitExpr) (k : Nat),
    (e.inst a k).toVExpr = e.toVExpr.inst a.toVExpr k
  | .bvar i, a, k => by
    unfold V2LitExpr.inst VExpr.inst
    by_cases h1 : i < k
    · simp [h1, V2LitExpr.toVExpr]
    · by_cases h2 : i = k
      · simp [h2, V2LitExpr.toVExpr, lpi_liftN_toVExpr]
      · simp [h1, h2, V2LitExpr.toVExpr]
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f x, a, k => by
    simp [V2LitExpr.inst, V2LitExpr.toVExpr, VExpr.inst, lpi_inst_toVExpr f, lpi_inst_toVExpr x]
  | .lam t b, a, k => by
    simp [V2LitExpr.inst, V2LitExpr.toVExpr, VExpr.inst, lpi_inst_toVExpr t, lpi_inst_toVExpr b]
  | .forallE t b, a, k => by
    simp [V2LitExpr.inst, V2LitExpr.toVExpr, VExpr.inst, lpi_inst_toVExpr t, lpi_inst_toVExpr b]
  | .natLit n, a, k => (lpi_trNatLit_inst n a.toVExpr k).symm
  | .strLit bs, a, k => (lpi_trStrLit_inst bs a.toVExpr k).symm

private theorem lpi_instL_toVExpr : ∀ (e : V2LitExpr) (ls : List VLevel),
    (e.instL ls).toVExpr = e.toVExpr.instL ls
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, ls => by
    simp [V2LitExpr.instL, V2LitExpr.toVExpr, VExpr.instL, lpi_instL_toVExpr f, lpi_instL_toVExpr a]
  | .lam t b, ls => by
    simp [V2LitExpr.instL, V2LitExpr.toVExpr, VExpr.instL, lpi_instL_toVExpr t, lpi_instL_toVExpr b]
  | .forallE t b, ls => by
    simp [V2LitExpr.instL, V2LitExpr.toVExpr, VExpr.instL, lpi_instL_toVExpr t, lpi_instL_toVExpr b]
  | .natLit n, ls => (lpi_trNatLit_instL n ls).symm
  | .strLit bs, ls => (lpi_trStrLit_instL bs ls).symm

private theorem lpi_vLevelEq_eq : ∀ {a b : VLevel}, v2PiVLevelEq a b = true → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => congrArg VLevel.succ (lpi_vLevelEq_eq h)
  | .max a1 b1, .max a2 b2, h => by
    simp only [v2PiVLevelEq, Bool.and_eq_true] at h; rw [lpi_vLevelEq_eq h.1, lpi_vLevelEq_eq h.2]
  | .imax a1 b1, .imax a2 b2, h => by
    simp only [v2PiVLevelEq, Bool.and_eq_true] at h; rw [lpi_vLevelEq_eq h.1, lpi_vLevelEq_eq h.2]
  | .param i, .param j, h => congrArg VLevel.param (Nat.eq_of_beq_eq_true h)
  | .zero, .succ _, h | .zero, .max _ _, h | .zero, .imax _ _, h | .zero, .param _, h
  | .succ _, .zero, h | .succ _, .max _ _, h | .succ _, .imax _ _, h | .succ _, .param _, h
  | .max _ _, .zero, h | .max _ _, .succ _, h | .max _ _, .imax _ _, h | .max _ _, .param _, h
  | .imax _ _, .zero, h | .imax _ _, .succ _, h | .imax _ _, .max _ _, h | .imax _ _, .param _, h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max _ _, h | .param _, .imax _ _, h =>
    by cases h

private theorem lpi_vLevelsEq_eq : ∀ {a b : List VLevel},
    UnivV2PostIndTc.v2PiVLevelsEq a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [UnivV2PostIndTc.v2PiVLevelsEq, Bool.and_eq_true] at h
    rw [lpi_vLevelEq_eq h.1, lpi_vLevelsEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem lpi_bytesEq_eq : ∀ {a b : List UInt8}, v2LitBytesEq a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [v2LitBytesEq, Bool.and_eq_true] at h
    rw [UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h.1)),
      lpi_bytesEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem lpi_litExprEq_eq : ∀ {a b : V2LitExpr}, v2LitExprEq a b = true → a = b
  | .bvar _, .bvar _, h => congrArg V2LitExpr.bvar (Nat.eq_of_beq_eq_true h)
  | .sort _, .sort _, h => congrArg V2LitExpr.sort (lpi_vLevelEq_eq h)
  | .const _ _, .const _ _, h => by
    simp only [v2LitExprEq, Bool.and_eq_true] at h
    rw [v2All5ZeroHypVNameEq_eq h.1, lpi_vLevelsEq_eq h.2]
  | .app _ _, .app _ _, h => by
    simp only [v2LitExprEq, Bool.and_eq_true] at h; rw [lpi_litExprEq_eq h.1, lpi_litExprEq_eq h.2]
  | .lam _ _, .lam _ _, h => by
    simp only [v2LitExprEq, Bool.and_eq_true] at h; rw [lpi_litExprEq_eq h.1, lpi_litExprEq_eq h.2]
  | .forallE _ _, .forallE _ _, h => by
    simp only [v2LitExprEq, Bool.and_eq_true] at h; rw [lpi_litExprEq_eq h.1, lpi_litExprEq_eq h.2]
  | .natLit _, .natLit _, h => congrArg V2LitExpr.natLit (Nat.eq_of_beq_eq_true h)
  | .strLit _, .strLit _, h => congrArg V2LitExpr.strLit (lpi_bytesEq_eq h)
  | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h | .bvar _, .lam _ _, h
  | .bvar _, .forallE _ _, h | .bvar _, .natLit _, h | .bvar _, .strLit _, h
  | .sort _, .bvar _, h | .sort _, .const _ _, h | .sort _, .app _ _, h | .sort _, .lam _ _, h
  | .sort _, .forallE _ _, h | .sort _, .natLit _, h | .sort _, .strLit _, h
  | .const _ _, .bvar _, h | .const _ _, .sort _, h | .const _ _, .app _ _, h
  | .const _ _, .lam _ _, h | .const _ _, .forallE _ _, h | .const _ _, .natLit _, h
  | .const _ _, .strLit _, h | .app _ _, .bvar _, h | .app _ _, .sort _, h
  | .app _ _, .const _ _, h | .app _ _, .lam _ _, h | .app _ _, .forallE _ _, h
  | .app _ _, .natLit _, h | .app _ _, .strLit _, h | .lam _ _, .bvar _, h
  | .lam _ _, .sort _, h | .lam _ _, .const _ _, h | .lam _ _, .app _ _, h
  | .lam _ _, .forallE _ _, h | .lam _ _, .natLit _, h | .lam _ _, .strLit _, h
  | .forallE _ _, .bvar _, h | .forallE _ _, .sort _, h | .forallE _ _, .const _ _, h
  | .forallE _ _, .app _ _, h | .forallE _ _, .lam _ _, h | .forallE _ _, .natLit _, h
  | .forallE _ _, .strLit _, h | .natLit _, .bvar _, h | .natLit _, .sort _, h
  | .natLit _, .const _ _, h | .natLit _, .app _ _, h | .natLit _, .lam _ _, h
  | .natLit _, .forallE _ _, h | .natLit _, .strLit _, h | .strLit _, .bvar _, h
  | .strLit _, .sort _, h | .strLit _, .const _ _, h | .strLit _, .app _ _, h
  | .strLit _, .lam _ _, h | .strLit _, .forallE _ _, h | .strLit _, .natLit _, h => by cases h

private theorem lpi_vLevelWfB_iff (U : Nat) : ∀ l : VLevel, v2PiVLevelWfB U l = true → l.WF U
  | .zero, _ => trivial
  | .succ l, h => lpi_vLevelWfB_iff U l h
  | .max a b, h => by
    simp only [v2PiVLevelWfB, Bool.and_eq_true] at h
    exact ⟨lpi_vLevelWfB_iff U a h.1, lpi_vLevelWfB_iff U b h.2⟩
  | .imax a b, h => by
    simp only [v2PiVLevelWfB, Bool.and_eq_true] at h
    exact ⟨lpi_vLevelWfB_iff U a h.1, lpi_vLevelWfB_iff U b h.2⟩
  | .param i, h => by unfold VLevel.WF; exact of_decide_eq_true h

private theorem lpi_levelNorm_equiv : ∀ l : VLevel, (v2LitLevelNorm l).Equiv l
  | .zero => fun _ => rfl
  | .succ l => fun v => congrArg Nat.succ (lpi_levelNorm_equiv l v)
  | .param _ => fun _ => rfl
  | .max a b => fun v => by
    unfold v2LitLevelNorm; dsimp only
    have ha := lpi_levelNorm_equiv a v; have hb := lpi_levelNorm_equiv b v
    by_cases he : v2PiVLevelEq (v2LitLevelNorm a) (v2LitLevelNorm b) = true
    · rw [ite_eq_left he]
      have hEq := lpi_vLevelEq_eq he
      simp only [VLevel.eval]; rw [← ha, ← hb, ← hEq]; unfold Nat.max; omega
    · rw [ite_eq_right he]
      cases hna : v2LitLevelNorm a <;> cases hnb : v2LitLevelNorm b <;>
        (rw [hna] at ha; rw [hnb] at hb; simp only [VLevel.eval] at ha hb ⊢;
          rw [← ha, ← hb]; try (simp only [Nat.max]; omega))
  | .imax a b => fun v => by
    unfold v2LitLevelNorm; dsimp only
    have ha := lpi_levelNorm_equiv a v; have hb := lpi_levelNorm_equiv b v
    cases hnb : v2LitLevelNorm b with
    | zero => rw [hnb] at hb; simp [VLevel.eval, ← hb]
    | succ b0 =>
      rw [hnb] at hb; dsimp only
      have hne : b.eval v ≠ 0 := by rw [← hb]; exact Nat.succ_ne_zero _
      by_cases he : v2PiVLevelEq (v2LitLevelNorm a) (.succ b0) = true
      · rw [ite_eq_left he]; have hEq := lpi_vLevelEq_eq he
        simp only [VLevel.eval, ite_eq_right hne]; rw [← ha, ← hb, ← hEq]; unfold Nat.max; omega
      · rw [ite_eq_right he]; simp only [VLevel.eval] at hb
        simp only [VLevel.eval, ite_eq_right hne, ha, hb]
    | max _ _ | imax _ _ | param _ =>
      rw [hnb] at hb; simp only [VLevel.eval] at hb; simp only [VLevel.eval, ha, hb]

private theorem lpi_vLevelEquivB_equiv {u w : VLevel} (h : v2LitVLevelEquivB u w = true) :
    u.Equiv w := fun v => by
  have h1 := lpi_levelNorm_equiv u v; have h2 := lpi_levelNorm_equiv w v
  rw [← h1, ← h2, lpi_vLevelEq_eq h]

private theorem lpi_unlift1?_liftN : ∀ (c : Nat) (e e0 : V2LitExpr),
    v2LpiUnlift1? c e = some e0 → e0.liftN 1 c = e
  | c, .bvar i, e0, h => by
    unfold v2LpiUnlift1? at h
    by_cases hlt : i < c
    · rw [ite_eq_left hlt] at h; injection h with hE; subst hE
      simp [V2LitExpr.liftN, show ¬ (c ≤ i) by omega]
    · rw [ite_eq_right hlt] at h
      by_cases heq : i = c
      · subst heq; simp at h
      · have hne : Nat.beq i c = false := beq_eq_false_iff_ne.mpr heq
        rw [hne] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [V2LitExpr.liftN, show c ≤ i - 1 by omega, ↓reduceIte]
        exact congrArg V2LitExpr.bvar (by omega)
  | _, .sort _, _, h => by injection h with hE; subst hE; rfl
  | _, .const _ _, _, h => by injection h with hE; subst hE; rfl
  | c, .app f a, e0, h => by
    unfold v2LpiUnlift1? at h
    cases hf : v2LpiUnlift1? c f with
    | none => rw [hf] at h; cases h
    | some f' =>
      cases ha : v2LpiUnlift1? c a with
      | none => rw [hf, ha] at h; cases h
      | some a' =>
        rw [hf, ha] at h; injection h with hE; subst hE
        simp [V2LitExpr.liftN, lpi_unlift1?_liftN c f f' hf, lpi_unlift1?_liftN c a a' ha]
  | c, .lam d b, e0, h => by
    unfold v2LpiUnlift1? at h
    cases hd : v2LpiUnlift1? c d with
    | none => rw [hd] at h; cases h
    | some d' =>
      cases hb : v2LpiUnlift1? (c + 1) b with
      | none => rw [hd, hb] at h; cases h
      | some b' =>
        rw [hd, hb] at h; injection h with hE; subst hE
        simp [V2LitExpr.liftN, lpi_unlift1?_liftN c d d' hd, lpi_unlift1?_liftN (c + 1) b b' hb]
  | c, .forallE d b, e0, h => by
    unfold v2LpiUnlift1? at h
    cases hd : v2LpiUnlift1? c d with
    | none => rw [hd] at h; cases h
    | some d' =>
      cases hb : v2LpiUnlift1? (c + 1) b with
      | none => rw [hd, hb] at h; cases h
      | some b' =>
        rw [hd, hb] at h; injection h with hE; subst hE
        simp [V2LitExpr.liftN, lpi_unlift1?_liftN c d d' hd, lpi_unlift1?_liftN (c + 1) b b' hb]
  | _, .natLit _, _, h => by injection h with hE; subst hE; rfl
  | _, .strLit _, _, h => by injection h with hE; subst hE; rfl

private theorem lpi_natListEq_eq : ∀ {a b : List Nat},
    UnivV2PostIndTc.v2PiNatListEq a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [UnivV2PostIndTc.v2PiNatListEq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, lpi_natListEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem lpi_levelsOkAt_props {U uvc : Nat} {ok0 : Bool} {val : Nat → Nat}
    {ls : List VLevel} (h : v2PiLitLevelsOkAt true U uvc ok0 val ls = true) :
    ls.length = uvc ∧ (∀ l ∈ ls, l.WF U) ∧
    (ls.map (VLevel.eval val) = List.replicate uvc 1 ∨
      (ok0 = true ∧ ls.map (VLevel.eval val) = List.replicate uvc 0)) := by
  unfold v2PiLitLevelsOkAt at h; dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.true_and] at h
  refine ⟨Nat.eq_of_beq_eq_true h.1.1, fun l hl => lpi_vLevelWfB_iff U l (h.1.2 l hl), ?_⟩
  rcases h.2 with h1 | ⟨h0, h2⟩
  · exact Or.inl (lpi_natListEq_eq h1)
  · exact Or.inr ⟨h0, lpi_natListEq_eq h2⟩

private theorem lpi_lookup_mem {tab : V2PiLitSymTab} {nm : VName} {uv : Nat} {ok0 : Bool}
    {ty : V2LitExpr} {oval : Option V2LitExpr}
    (h : v2PiLitLookup tab nm = some (uv, ok0, ty, oval)) : (nm, uv, ok0, ty, oval) ∈ tab := by
  unfold v2PiLitLookup at h
  cases hf : tab.find? (fun e => v2All5ZeroHypVNameEq e.1 nm) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    have hMem := List.mem_of_find?_eq_some hf
    have hNm := v2All5ZeroHypVNameEq_eq (by simpa using List.find?_some hf)
    rcases e with ⟨e1, e2⟩; dsimp only at h hNm; subst hNm; subst h; exact hMem

private theorem lpi_vExpr_instL_params (uv : Nat) (ls : List VLevel) (hlen : ls.length = uv)
    (c : VName) : (VExpr.const c (VLevel.params uv)).instL ls = .const c ls := by
  have hL : (VLevel.params uv).map (VLevel.inst ls) = ls := by
    apply List.ext_getElem (by simp [VLevel.params, hlen])
    intro i _ hi2
    simp [VLevel.params, VLevel.inst, List.getD, List.getElem?_eq_getElem hi2]
  simp [VExpr.instL, hL]

private theorem lpi_getElem?_to_vLookup :
    ∀ (Γ : List V2LitExpr) (i : Nat) (T : V2LitExpr),
      Γ[i]? = some T → VLookup (Γ.map V2LitExpr.toVExpr) i (T.toVExpr.liftN (i + 1) 0)
  | [], _, _, h => by cases h
  | _ :: _, 0, T, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact .zero
  | _ :: rest, i + 1, T, h => by
    simp only [List.getElem?_cons_succ] at h
    have hprev := lpi_getElem?_to_vLookup rest i T h
    have hlift : T.toVExpr.liftN (i + 1 + 1) 0 = (T.toVExpr.liftN (i + 1) 0).liftN 1 0 :=
      (VExpr.liftN_liftN_same T.toVExpr (i + 1) 1 0).symm
    rw [hlift]; exact .succ hprev

private theorem lpi_trNatLit_hasConst {p : VName → Bool}
    (hZ : p vNameNatZero = false) (hS : p vNameNatSucc = false) :
    ∀ n : Nat, (trNatLit n).hasConst p = false
  | 0 => hZ
  | n + 1 => by simp [trNatLit, vNatSucc, VExpr.hasConst, hS, lpi_trNatLit_hasConst hZ hS n]

private theorem lpi_trStrLit_hasConst {p : VName → Bool}
    (hZ : p vNameNatZero = false) (hS : p vNameNatSucc = false)
    (hCh : p vNameChar = false) (hOfN : p vNameCharOfNat = false)
    (hNil : p vNameListNil = false) (hCons : p vNameListCons = false)
    (hOfL : p vNameStringOfList = false) (bs : List UInt8) :
    (trStrLit bs).hasConst p = false := by
  unfold trStrLit; dsimp only; simp only [VExpr.hasConst, hOfL, Bool.false_or]
  generalize lkUtf8CodePoints bs = cps
  induction cps with
  | nil => simp [VExpr.hasConst, hNil, hCh]
  | cons cp rest ih => simp [VExpr.hasConst, hCons, hCh, hOfN, lpi_trNatLit_hasConst hZ hS, ih]

private theorem lpi_constB {bud : VBudget} {env : Spec.VEnv} {U : Nat} {val : Nat → Nat}
    {Γ : List VExpr} {c : VName} {ci : VConstant} {ls : List VLevel}
    (hc : env.constants c = some ci) (hlen : ls.length = ci.uvars) (hwf : ∀ l ∈ ls, l.WF U)
    (hok : bud.okConst c (ls.map (VLevel.eval val))) :
    HasTypeB (fun k => k ≤ 8) bud env U val Γ (.const c ls) (ci.type.instL ls) :=
  .constDF hc hlen hlen hwf hwf (VLevel.listEquiv_refl ls) hok

private theorem lpi_wf1 {U : Nat} {u : VLevel} (hu : u.WF U) :
    ∀ l ∈ ([u] : List VLevel), l.WF U := by
  intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact hu

private theorem lpi_wf2 {U : Nat} {u v : VLevel} (hu : u.WF U) (hv : v.WF U) :
    ∀ l ∈ ([u, v] : List VLevel), l.WF U := by
  intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> assumption

private theorem lpi_chkTy_sound {budSub : VBudget} {env : Spec.VEnv} {U : Nat} {val : Nat → Nat}
    {inf : List V2LitExpr → V2LitExpr → Option V2LitExpr}
    {defEq : List V2LitExpr → V2LitExpr → V2LitExpr → Option V2LitExpr}
    {Γ : List V2LitExpr} {e expected : V2LitExpr}
    (ihInf : ∀ Γ' x T', inf Γ' x = some T' →
      HasTypeB (fun k => k ≤ 8) budSub env U val (Γ'.map V2LitExpr.toVExpr) x.toVExpr T'.toVExpr ∧
      x.toVExpr.WF U Γ'.length ∧
      x.toVExpr.hasConst (fun n => (env.constants n).isNone) = false)
    (ihDef : ∀ Γ' x1 x2 T', defEq Γ' x1 x2 = some T' →
      IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ'.map V2LitExpr.toVExpr)
        x1.toVExpr x2.toVExpr T'.toVExpr)
    (h : v2LpiChkTy val inf defEq Γ e expected = true) :
    HasTypeB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
      e.toVExpr expected.toVExpr ∧
    e.toVExpr.WF U Γ.length ∧
    e.toVExpr.hasConst (fun n => (env.constants n).isNone) = false := by
  unfold v2LpiChkTy at h
  cases hte : inf Γ e with
  | none => rw [hte] at h; cases h
  | some te =>
    rw [hte] at h; dsimp only at h
    obtain ⟨htE, hwfE, hhcE⟩ := ihInf Γ e te hte
    by_cases he : v2LitExprEq te expected = true
    · exact ⟨(lpi_litExprEq_eq he) ▸ htE, hwfE, hhcE⟩
    · rw [ite_eq_right he] at h
      cases hd : defEq Γ te expected with
      | none => rw [hd] at h; cases h
      | some td =>
        rw [hd] at h; cases td with
        | sort ua => exact ⟨.defeq (Nat.le_of_ble_eq_true h) (ihDef _ _ _ _ hd) htE, hwfE, hhcE⟩
        | _ => cases h

/-! ## 2. Modular Component Soundness (`specialConst`, `whnfIota`, `defEqStruct`, `defEqEtaL`) -/

private theorem lpi_specialConst_sound {st : V2PiLpiSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {lkenvC : LkEnv} {U : Nat} {val : Nat → Nat} {Γ : List V2LitExpr}
    {c : VName} {ls : List VLevel} {T : V2LitExpr}
    (hSt : v2PiLpiSymTabInv st budSub env lkenvC)
    (h : v2PiLpiSpecialConst st.1 U val c ls = some T) :
    HasTypeB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
      (.const c ls) T.toVExpr ∧
    (VExpr.const c ls).WF U Γ.length ∧
    (VExpr.const c ls).hasConst (fun n => (env.constants n).isNone) = false := by
  obtain ⟨_, hN, hE, hB, hQ⟩ := hSt
  unfold v2PiLpiSpecialConst at h
  rcases st with ⟨⟨hasNat, hasEq, hasBA, hasQuot⟩, tab⟩; dsimp only at h hN hE hB hQ
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨_, _, _, hRec, _, _, _, _, _, hok⟩ := hN hc.1
    have hEq := v2All5ZeroHypVNameEq_eq hc.2; subst hEq
    cases ls with | nil => cases h | cons u tl => cases tl with | cons _ _ => cases h | nil =>
      dsimp only at h; split at h
      · rename_i hu; simp only [Bool.and_eq_true] at hu; injection h with hT; subst hT
        have huWf := lpi_vLevelWfB_iff U u hu.1; rw [lpi_instL_toVExpr]
        exact ⟨lpi_constB hRec rfl (lpi_wf1 huWf) (hok _ (Nat.le_of_ble_eq_true hu.2)).1,
          ⟨lpi_wf1 huWf, trivial⟩, by simp [VExpr.hasConst, hRec]⟩
      · cases h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨_, _, _, hRec, _, _, _, _, hok, _⟩ := hB hc.1
    have hEq := v2All5ZeroHypVNameEq_eq hc.2; subst hEq
    cases ls with | nil => cases h | cons u tl => cases tl with | cons _ _ => cases h | nil =>
      dsimp only at h; split at h
      · rename_i hu; simp only [Bool.and_eq_true] at hu; injection h with hT; subst hT
        have huWf := lpi_vLevelWfB_iff U u hu.1; rw [lpi_instL_toVExpr]
        exact ⟨lpi_constB hRec rfl (lpi_wf1 huWf) (hok _ (Nat.le_of_ble_eq_true hu.2)).1,
          ⟨lpi_wf1 huWf, trivial⟩, by simp [VExpr.hasConst, hRec]⟩
      · cases h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨hEqC, _, _, hok1, hok0, _⟩ := hE hc.1
    have hEq := v2All5ZeroHypVNameEq_eq hc.2; subst hEq
    cases ls with | nil => cases h | cons v tl => cases tl with | cons _ _ => cases h | nil =>
      dsimp only at h; split at h
      · rename_i hv; simp only [Bool.and_eq_true, Bool.or_eq_true] at hv
        injection h with hT; subst hT; have hvWf := lpi_vLevelWfB_iff U v hv.1
        have hok : budSub.okConst vNameEq [v.eval val] := hv.2.elim
          (fun h1 => Nat.eq_of_beq_eq_true h1 ▸ hok1) (fun h0 => Nat.eq_of_beq_eq_true h0 ▸ hok0)
        rw [lpi_instL_toVExpr, v2LpiEqTypeLit, v2LitExprOfVExpr_toVExpr]
        exact ⟨lpi_constB hEqC rfl (lpi_wf1 hvWf) hok, ⟨lpi_wf1 hvWf, trivial⟩,
          by simp [VExpr.hasConst, hEqC]⟩
      · cases h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hRfC, _, _, _, hok1, hok0, _⟩ := hE hc.1
    have hEq := v2All5ZeroHypVNameEq_eq hc.2; subst hEq
    cases ls with | nil => cases h | cons v tl => cases tl with | cons _ _ => cases h | nil =>
      dsimp only at h; split at h
      · rename_i hv; simp only [Bool.and_eq_true, Bool.or_eq_true] at hv
        injection h with hT; subst hT; have hvWf := lpi_vLevelWfB_iff U v hv.1
        have hok : budSub.okConst vNameEqRefl [v.eval val] := hv.2.elim
          (fun h1 => Nat.eq_of_beq_eq_true h1 ▸ hok1) (fun h0 => Nat.eq_of_beq_eq_true h0 ▸ hok0)
        rw [lpi_instL_toVExpr, v2LpiEqReflTypeLit, v2LitExprOfVExpr_toVExpr]
        exact ⟨lpi_constB hRfC rfl (lpi_wf1 hvWf) hok, ⟨lpi_wf1 hvWf, trivial⟩,
          by simp [VExpr.hasConst, hRfC]⟩
      · cases h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨_, _, hRec, _, _, _, _, _, hok⟩ := hE hc.1
    have hEq := v2All5ZeroHypVNameEq_eq hc.2; subst hEq
    cases ls with | nil => cases h | cons u tl => cases tl with | nil => cases h | cons v tl2 =>
      cases tl2 with | cons _ _ => cases h | nil =>
        dsimp only at h; split at h
        · rename_i huv; simp only [Bool.and_eq_true, Bool.or_eq_true] at huv
          injection h with hT; subst hT
          have huWf := lpi_vLevelWfB_iff U u huv.1.1.1; have hvWf := lpi_vLevelWfB_iff U v huv.1.1.2
          have hu8 := Nat.le_of_ble_eq_true huv.1.2
          have hok' : budSub.okConst vNameEq.mkRec [u.eval val, v.eval val] := huv.2.elim
            (fun h1 => Nat.eq_of_beq_eq_true h1 ▸ (hok _ hu8).1)
            (fun h0 => Nat.eq_of_beq_eq_true h0 ▸ (hok _ hu8).2.1)
          rw [lpi_instL_toVExpr]
          exact ⟨lpi_constB hRec rfl (lpi_wf2 huWf hvWf) hok', ⟨lpi_wf2 huWf hvWf, trivial⟩,
            by simp [VExpr.hasConst, hRec]⟩
        · cases h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨hQI, hok1, _⟩ := hQ hc.1; have hEq := v2All5ZeroHypVNameEq_eq hc.2; subst hEq
    cases ls with | nil => cases h | cons u tl => cases tl with | cons _ _ => cases h | nil =>
      dsimp only at h; split at h
      · rename_i hu; simp only [Bool.and_eq_true] at hu; injection h with hT; subst hT
        have huWf := lpi_vLevelWfB_iff U u hu.1
        rw [lpi_instL_toVExpr, v2LpiQuotTypeLit, v2LitExprOfVExpr_toVExpr]
        exact ⟨lpi_constB hQI.1 rfl (lpi_wf1 huWf) (hok1 _ (Nat.le_of_ble_eq_true hu.2)).1,
          ⟨lpi_wf1 huWf, trivial⟩, by simp [VExpr.hasConst, hQI.1]⟩
      · cases h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨hQI, hok1, _⟩ := hQ hc.1; have hEq := v2All5ZeroHypVNameEq_eq hc.2; subst hEq
    cases ls with | nil => cases h | cons u tl => cases tl with | cons _ _ => cases h | nil =>
      dsimp only at h; split at h
      · rename_i hu; simp only [Bool.and_eq_true] at hu; injection h with hT; subst hT
        have huWf := lpi_vLevelWfB_iff U u hu.1
        rw [lpi_instL_toVExpr, v2LpiQuotMkTypeLit, v2LitExprOfVExpr_toVExpr]
        exact ⟨lpi_constB hQI.2.1 rfl (lpi_wf1 huWf) (hok1 _ (Nat.le_of_ble_eq_true hu.2)).2.1,
          ⟨lpi_wf1 huWf, trivial⟩, by simp [VExpr.hasConst, hQI.2.1]⟩
      · cases h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨hQI, _, hok2⟩ := hQ hc.1; have hEq := v2All5ZeroHypVNameEq_eq hc.2; subst hEq
    cases ls with | nil => cases h | cons u tl => cases tl with | nil => cases h | cons v tl2 =>
      cases tl2 with | cons _ _ => cases h | nil =>
        dsimp only at h; split at h
        · rename_i huv; simp only [Bool.and_eq_true] at huv; injection h with hT; subst hT
          have huWf := lpi_vLevelWfB_iff U u huv.1.1.1; have hvWf := lpi_vLevelWfB_iff U v huv.1.1.2
          rw [lpi_instL_toVExpr, v2LpiQuotLiftTypeLit, v2LitExprOfVExpr_toVExpr]
          exact ⟨lpi_constB hQI.2.2.1 rfl (lpi_wf2 huWf hvWf)
              (hok2 _ _ (Nat.le_of_ble_eq_true huv.1.2) (Nat.le_of_ble_eq_true huv.2)).1,
            ⟨lpi_wf2 huWf hvWf, trivial⟩, by simp [VExpr.hasConst, hQI.2.2.1]⟩
        · cases h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc
    obtain ⟨hQI, hok1, _⟩ := hQ hc.1; have hEq := v2All5ZeroHypVNameEq_eq hc.2; subst hEq
    cases ls with | nil => cases h | cons u tl => cases tl with | cons _ _ => cases h | nil =>
      dsimp only at h; split at h
      · rename_i hu; simp only [Bool.and_eq_true] at hu; injection h with hT; subst hT
        have huWf := lpi_vLevelWfB_iff U u hu.1
        rw [lpi_instL_toVExpr, v2LpiQuotIndTypeLit, v2LitExprOfVExpr_toVExpr]
        exact ⟨lpi_constB hQI.2.2.2.1 rfl (lpi_wf1 huWf)
            (hok1 _ (Nat.le_of_ble_eq_true hu.2)).2.2.1,
          ⟨lpi_wf1 huWf, trivial⟩, by simp [VExpr.hasConst, hQI.2.2.2.1]⟩
      · cases h
  · cases h

private theorem lpi_whnfIota_sound {st : V2PiLpiSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {lkenvC : LkEnv} {U : Nat} {val : Nat → Nat}
    {inf : List V2LitExpr → V2LitExpr → Option V2LitExpr}
    {defEq : List V2LitExpr → V2LitExpr → V2LitExpr → Option V2LitExpr}
    {Γ : List V2LitExpr} {e0 e' T : V2LitExpr}
    (hcl : env.Closed) (hSt : v2PiLpiSymTabInv st budSub env lkenvC)
    (ihInf : ∀ Γ' x T', inf Γ' x = some T' →
      HasTypeB (fun k => k ≤ 8) budSub env U val (Γ'.map V2LitExpr.toVExpr) x.toVExpr T'.toVExpr ∧
      x.toVExpr.WF U Γ'.length ∧
      x.toVExpr.hasConst (fun n => (env.constants n).isNone) = false)
    (ihDef : ∀ Γ' x1 x2 T', defEq Γ' x1 x2 = some T' →
      IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ'.map V2LitExpr.toVExpr)
        x1.toVExpr x2.toVExpr T'.toVExpr)
    (hI : v2PiLpiWhnfIota st.1 U val inf defEq Γ e0 = some (e', T)) :
    IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
      e0.toVExpr e'.toVExpr T.toVExpr := by
  obtain ⟨_, hNatF, hEqF, hBAF, hQuotF⟩ := hSt
  have hChk : ∀ {x y : V2LitExpr}, v2LpiChkTy val inf defEq Γ x y = true →
      HasTypeB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr) x.toVExpr y.toVExpr :=
    fun h => (lpi_chkTy_sound ihInf ihDef h).1
  unfold v2PiLpiWhnfIota at hI; dsimp only at hI
  split at hI
  · rename_i c u motive minor cmk a0
    split at hI
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      split at hI
      · rename_i hck; simp only [Bool.and_eq_true] at hck
        simp only [Option.some.injEq, Prod.mk.injEq] at hI; rcases hI with ⟨rfl, rfl⟩
        have hC := v2All5ZeroHypVNameEq_eq hc.1.1.1.2; have hMk := v2All5ZeroHypVNameEq_eq hc.1.1.2
        subst hC hMk
        obtain ⟨hNatC, hBAC, hMkC, hRecC, hokN, hokBA, hokMk, hDf, hokR, _⟩ := hBAF hc.1.1.1.1
        have huWf := lpi_vLevelWfB_iff U u hc.1.2; have hu7 := Nat.le_of_ble_eq_true hc.2
        have hMot := hChk hck.1.1; have hMin := hChk hck.1.2; have hA := hChk hck.2
        simp only [V2LitExpr.toVExpr, lpi_liftN_toVExpr] at hMin
        exact v2Lpi_ba_iota_sound hcl hNatC hBAC hMkC hRecC hokN hokBA hokMk hDf
          (hokR _ (by omega)).1 (hokR _ (by omega)).2 huWf hu7 hMot hMin hA
      · cases hI
    · cases hI
  · rename_i c u motive z s major
    split at hI
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      have hC := v2All5ZeroHypVNameEq_eq hc.1.1.2; subst hC
      obtain ⟨hNatC, hZC, hSC, hRecC, hokN, hokZ, hokS, hDfZ, hDfS, hokR⟩ := hNatF hc.1.1.1
      have huWf := lpi_vLevelWfB_iff U u hc.1.2; have hu7 := Nat.le_of_ble_eq_true hc.2
      cases major with
      | const cz ls =>
        cases ls with
        | cons _ _ => cases hI
        | nil =>
          dsimp only at hI; split at hI
          · rename_i hck; simp only [Bool.and_eq_true] at hck
            simp only [Option.some.injEq, Prod.mk.injEq] at hI; rcases hI with ⟨rfl, rfl⟩
            have hCz := v2All5ZeroHypVNameEq_eq hck.1.1.1; subst hCz
            have hMot := hChk hck.1.1.2; have hZt := hChk hck.1.2; have hSt0 := hChk hck.2
            simp only [V2LitExpr.toVExpr, lpi_liftN_toVExpr] at hSt0
            exact v2Lpi_nat_iota_zero_sound hcl hNatC hZC hSC hRecC hokN hokZ hokS hDfZ
              (hokR _ (by omega)).1 (hokR _ (by omega)).2.1 huWf hu7 hMot hZt hSt0
          · cases hI
      | natLit k =>
        cases k with
        | zero =>
          dsimp only at hI; split at hI
          · rename_i hck; simp only [Bool.and_eq_true] at hck
            simp only [Option.some.injEq, Prod.mk.injEq] at hI; rcases hI with ⟨rfl, rfl⟩
            have hMot := hChk hck.1.1; have hZt := hChk hck.1.2; have hSt0 := hChk hck.2
            simp only [V2LitExpr.toVExpr, lpi_liftN_toVExpr] at hSt0
            exact v2Lpi_nat_iota_zero_sound hcl hNatC hZC hSC hRecC hokN hokZ hokS hDfZ
              (hokR _ (by omega)).1 (hokR _ (by omega)).2.1 huWf hu7 hMot hZt hSt0
          · cases hI
        | succ k' =>
          dsimp only at hI; split at hI
          · rename_i hck; simp only [Bool.and_eq_true] at hck
            simp only [Option.some.injEq, Prod.mk.injEq] at hI; rcases hI with ⟨rfl, rfl⟩
            have hMot := hChk hck.1.1.1; have hZt := hChk hck.1.1.2
            have hSt0 := hChk hck.1.2; have hNt := hChk hck.2
            simp only [V2LitExpr.toVExpr, lpi_liftN_toVExpr] at hSt0
            exact v2Lpi_nat_iota_succ_sound hcl hNatC hZC hSC hRecC hokN hokZ hokS hDfS
              (hokR _ (by omega)).1 (hokR _ (by omega)).2.2 huWf hu7 hMot hZt hSt0 hNt
          · cases hI
      | app g0 n =>
        cases g0 with
        | const cs ls =>
          cases ls with
          | cons _ _ => cases hI
          | nil =>
            dsimp only at hI; split at hI
            · rename_i hck; simp only [Bool.and_eq_true] at hck
              simp only [Option.some.injEq, Prod.mk.injEq] at hI; rcases hI with ⟨rfl, rfl⟩
              have hCs := v2All5ZeroHypVNameEq_eq hck.1.1.1.1; subst hCs
              have hMot := hChk hck.1.1.1.2; have hZt := hChk hck.1.1.2
              have hSt0 := hChk hck.1.2; have hNt := hChk hck.2
              simp only [V2LitExpr.toVExpr, lpi_liftN_toVExpr] at hSt0
              exact v2Lpi_nat_iota_succ_sound hcl hNatC hZC hSC hRecC hokN hokZ hokS hDfS
                (hokR _ (by omega)).1 (hokR _ (by omega)).2.2 huWf hu7 hMot hZt hSt0 hNt
            · cases hI
        | _ => cases hI
      | bvar _ | sort _ | lam _ _ | forallE _ _ | strLit _ => cases hI
    · cases hI
  · rename_i c u v α a0 motive h0 b cr v' α' a'
    split at hI
    · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      split at hI
      · rename_i hck; simp only [Bool.and_eq_true] at hck
        simp only [Option.some.injEq, Prod.mk.injEq] at hI; rcases hI with ⟨rfl, rfl⟩
        have hC := v2All5ZeroHypVNameEq_eq hc.1.1.1.1.1.1.1.1.1.2
        have hRf := v2All5ZeroHypVNameEq_eq hc.1.1.1.1.1.1.1.1.2
        have hvEq := lpi_vLevelEq_eq hc.1.1.1.2; have hαEq := lpi_litExprEq_eq hc.1.1.2
        have haEq := lpi_litExprEq_eq hc.1.2; have hbEq := lpi_litExprEq_eq hc.2
        rcases hC with rfl; rcases hRf with rfl; rcases hvEq.symm with rfl
        rcases hαEq.symm with rfl; rcases haEq.symm with rfl; rcases hbEq.symm with rfl
        obtain ⟨hEqC, hRfC, hRecC, hokE1, hokE0, hokR1, hokR0, hDf, hokRec⟩ :=
          hEqF hc.1.1.1.1.1.1.1.1.1.1
        have huWf := lpi_vLevelWfB_iff U u hc.1.1.1.1.1.1.1.2
        have hvWf := lpi_vLevelWfB_iff U v hc.1.1.1.1.1.1.2
        have hu7 := Nat.le_of_ble_eq_true hc.1.1.1.1.1.2
        have hvCase := hc.1.1.1.1.2
        have hv7 : v.eval val ≤ 7 := hvCase.elim
          (fun h1 => by rw [Nat.eq_of_beq_eq_true h1]; omega)
          (fun h0 => by rw [Nat.eq_of_beq_eq_true h0]; omega)
        have hokEq : budSub.okConst vNameEq [v.eval val] := hvCase.elim
          (fun h1 => Nat.eq_of_beq_eq_true h1 ▸ hokE1) (fun h0 => Nat.eq_of_beq_eq_true h0 ▸ hokE0)
        have hokRf : budSub.okConst vNameEqRefl [v.eval val] := hvCase.elim
          (fun h1 => Nat.eq_of_beq_eq_true h1 ▸ hokR1) (fun h0 => Nat.eq_of_beq_eq_true h0 ▸ hokR0)
        have hokRc : budSub.okConst vNameEq.mkRec [u.eval val, v.eval val] := hvCase.elim
          (fun h1 => Nat.eq_of_beq_eq_true h1 ▸ (hokRec _ (by omega)).1)
          (fun h0 => Nat.eq_of_beq_eq_true h0 ▸ (hokRec _ (by omega)).2.1)
        have hokDf : budSub.okDefEq v2LpiEqIotaDefEq [u.eval val, v.eval val] := hvCase.elim
          (fun h1 => Nat.eq_of_beq_eq_true h1 ▸ (hokRec _ (by omega)).2.2.1)
          (fun h0 => Nat.eq_of_beq_eq_true h0 ▸ (hokRec _ (by omega)).2.2.2)
        have hα := hChk hck.1.1.1; have ha := hChk hck.1.1.2
        have hMot := hChk hck.1.2; have hh := hChk hck.2
        simp only [V2LitExpr.toVExpr, lpi_liftN_toVExpr] at hMot hh ⊢
        exact v2Lpi_eq_iota_sound hcl hEqC hRfC hRecC hokEq hokRf hDf hokRc hokDf
          huWf hvWf hu7 hv7 hα ha hMot hh
      · cases hI
    · cases hI
  · rename_i c u v α r β f0 h0 cmk u' α' r' a0
    split at hI
    · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      split at hI
      · rename_i hck; simp only [Bool.and_eq_true] at hck
        simp only [Option.some.injEq, Prod.mk.injEq] at hI; rcases hI with ⟨rfl, rfl⟩
        have hC := v2All5ZeroHypVNameEq_eq hc.1.1.1.1.1.1.1.1.2
        have hMk := v2All5ZeroHypVNameEq_eq hc.1.1.1.1.1.1.1.2
        have huEq := lpi_vLevelEq_eq hc.1.1.2; have hαEq := lpi_litExprEq_eq hc.1.2
        have hrEq := lpi_litExprEq_eq hc.2
        rcases hC with rfl; rcases hMk with rfl; rcases huEq.symm with rfl
        rcases hαEq.symm with rfl; rcases hrEq.symm with rfl
        obtain ⟨hEqC, _, _, hokE1, hokE0, _⟩ := hEqF hc.1.1.1.1.1.1.1.1.1.1
        obtain ⟨hQI, hok1, hok2⟩ := hQuotF hc.1.1.1.1.1.1.1.1.1.2
        have huWf := lpi_vLevelWfB_iff U u hc.1.1.1.1.1.1.2
        have hvWf := lpi_vLevelWfB_iff U v hc.1.1.1.1.1.2
        have hu7 := Nat.le_of_ble_eq_true hc.1.1.1.1.2; have hvCase := hc.1.1.1.2
        have hv7 : v.eval val ≤ 7 := hvCase.elim
          (fun h1 => by rw [Nat.eq_of_beq_eq_true h1]; omega)
          (fun h0 => by rw [Nat.eq_of_beq_eq_true h0]; omega)
        have hokEq : budSub.okConst vNameEq [v.eval val] := hvCase.elim
          (fun h1 => Nat.eq_of_beq_eq_true h1 ▸ hokE1) (fun h0 => Nat.eq_of_beq_eq_true h0 ▸ hokE0)
        have hα := hChk hck.1.1.1.1.1; have hr := hChk hck.1.1.1.1.2
        have hβ := hChk hck.1.1.1.2; have hf := hChk hck.1.1.2
        have hh := hChk hck.1.2; have ha := hChk hck.2
        simp only [V2LitExpr.toVExpr, lpi_liftN_toVExpr] at hr hf hh ⊢
        exact v2Lpi_quot_lift_sound hcl hEqC hQI hokEq (hok1 _ (by omega)).2.1
          (hok2 _ _ (by omega) (by omega)).1 (hok2 _ _ (by omega) (by omega)).2
          huWf hvWf hu7 hv7 hα hr hβ hf hh ha
      · cases hI
    · cases hI
  · cases hI

private theorem lpi_defEqStruct_sound {tab : V2PiLitSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {U : Nat} {val : Nat → Nat}
    {defEq : List V2LitExpr → V2LitExpr → V2LitExpr → Option V2LitExpr}
    {Γ : List V2LitExpr} {e1 e2 T : V2LitExpr}
    (hTab : v2PiLitSymTabInv tab budSub env)
    (ihDef : ∀ Γ' x1 x2 T', defEq Γ' x1 x2 = some T' →
      IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ'.map V2LitExpr.toVExpr)
        x1.toVExpr x2.toVExpr T'.toVExpr)
    (hSt0 : v2PiLpiDefEqStruct tab U val defEq Γ e1 e2 = some T) :
    IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
      e1.toVExpr e2.toVExpr T.toVExpr := by
  unfold v2PiLpiDefEqStruct at hSt0
  split at hSt0
  · rename_i c; split at hSt0
    · rename_i hc; simp only [Bool.and_eq_true] at hc; injection hSt0 with hT; subst hT
      have hC := v2All5ZeroHypVNameEq_eq hc.1; subst hC
      obtain ⟨_, _, hZ, hokZ, hS, hokS⟩ := v2LitHasNatTab_props hTab hc.2
      exact v2Lit_trNatLit_hasTypeB hZ hS hokZ hokS 0
    · cases hSt0
  · rename_i c; split at hSt0
    · rename_i hc; simp only [Bool.and_eq_true] at hc; injection hSt0 with hT; subst hT
      have hC := v2All5ZeroHypVNameEq_eq hc.1; subst hC
      obtain ⟨_, _, hZ, hokZ, hS, hokS⟩ := v2LitHasNatTab_props hTab hc.2
      exact v2Lit_trNatLit_hasTypeB hZ hS hokZ hokS 0
    · cases hSt0
  · rename_i c n k'; split at hSt0
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      have hC := v2All5ZeroHypVNameEq_eq hc.1; subst hC
      obtain ⟨_, _, _, _, hS, hokS⟩ := v2LitHasNatTab_props hTab hc.2
      have hST : HasTypeB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
          (.const vNameNatSucc []) (.forallE (.const vNameNat []) (.const vNameNat [])) :=
        lpi_constB hS rfl (fun _ hm => nomatch hm) hokS
      cases hd : defEq Γ n (.natLit k') with | none => rw [hd] at hSt0; cases hSt0 | some tn =>
        rw [hd] at hSt0; dsimp only at hSt0
        by_cases htn : v2LitExprEq tn (.const vNameNat []) = true
        · rw [ite_eq_left htn] at hSt0; injection hSt0 with hT; subst hT
          have hTnE := lpi_litExprEq_eq htn; subst hTnE
          simpa [V2LitExpr.toVExpr, trNatLit, vNatSucc, VExpr.inst] using
            IsDefEqB.appDF hST (ihDef _ _ _ _ hd)
        · rw [ite_eq_right htn] at hSt0
          cases hdt : defEq Γ tn (.const vNameNat []) with
          | none => rw [hdt] at hSt0; cases hSt0
          | some td =>
            rw [hdt] at hSt0; cases td with
            | sort u =>
              dsimp only at hSt0; split at hSt0
              · rename_i hBu; injection hSt0 with hT; subst hT
                simpa [V2LitExpr.toVExpr, trNatLit, vNatSucc, VExpr.inst] using
                  IsDefEqB.appDF hST (.defeq (Nat.le_of_ble_eq_true hBu)
                    (ihDef _ _ _ _ hdt) (ihDef _ _ _ _ hd))
              · cases hSt0
            | _ => cases hSt0
    · cases hSt0
  · rename_i k' c n; split at hSt0
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      have hC := v2All5ZeroHypVNameEq_eq hc.1; subst hC
      obtain ⟨_, _, _, _, hS, hokS⟩ := v2LitHasNatTab_props hTab hc.2
      have hST : HasTypeB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
          (.const vNameNatSucc []) (.forallE (.const vNameNat []) (.const vNameNat [])) :=
        lpi_constB hS rfl (fun _ hm => nomatch hm) hokS
      cases hd : defEq Γ (.natLit k') n with | none => rw [hd] at hSt0; cases hSt0 | some tn =>
        rw [hd] at hSt0; dsimp only at hSt0
        by_cases htn : v2LitExprEq tn (.const vNameNat []) = true
        · rw [ite_eq_left htn] at hSt0; injection hSt0 with hT; subst hT
          have hTnE := lpi_litExprEq_eq htn; subst hTnE
          simpa [V2LitExpr.toVExpr, trNatLit, vNatSucc, VExpr.inst] using
            IsDefEqB.appDF hST (ihDef _ _ _ _ hd)
        · rw [ite_eq_right htn] at hSt0
          cases hdt : defEq Γ tn (.const vNameNat []) with
          | none => rw [hdt] at hSt0; cases hSt0
          | some td =>
            rw [hdt] at hSt0; cases td with
            | sort u =>
              dsimp only at hSt0; split at hSt0
              · rename_i hBu; injection hSt0 with hT; subst hT
                simpa [V2LitExpr.toVExpr, trNatLit, vNatSucc, VExpr.inst] using
                  IsDefEqB.appDF hST (.defeq (Nat.le_of_ble_eq_true hBu)
                    (ihDef _ _ _ _ hdt) (ihDef _ _ _ _ hd))
              · cases hSt0
            | _ => cases hSt0
    · cases hSt0
  · rename_i u w; split at hSt0
    · rename_i hc; simp only [Bool.and_eq_true] at hc; injection hSt0 with hT; subst hT
      exact .sortDF (lpi_vLevelWfB_iff U u hc.1.1.1) (lpi_vLevelWfB_iff U w hc.1.1.2)
        (lpi_vLevelEquivB_equiv hc.1.2) (Nat.le_of_ble_eq_true hc.2)
    · cases hSt0
  · rename_i f1 a1 f2 a2
    cases hf : defEq Γ f1 f2 with | none => rw [hf] at hSt0; cases hSt0 | some tf =>
      rw [hf] at hSt0; cases tf with
      | forallE A B =>
        cases ha : defEq Γ a1 a2 with | none => rw [ha] at hSt0; cases hSt0 | some ta =>
          rw [ha] at hSt0; dsimp only at hSt0
          have hF := ihDef _ _ _ _ hf; have hA := ihDef _ _ _ _ ha
          by_cases hEqA : v2LitExprEq ta A = true
          · rw [ite_eq_left hEqA] at hSt0; injection hSt0 with hT; subst hT
            rw [lpi_inst_toVExpr]; exact .appDF hF ((lpi_litExprEq_eq hEqA) ▸ hA)
          · rw [ite_eq_right hEqA] at hSt0
            cases hd : defEq Γ ta A with | none => rw [hd] at hSt0; cases hSt0 | some td =>
              rw [hd] at hSt0; cases td with
              | sort ua =>
                dsimp only at hSt0; split at hSt0
                · rename_i hBua; injection hSt0 with hT; subst hT; rw [lpi_inst_toVExpr]
                  exact .appDF hF (.defeq (Nat.le_of_ble_eq_true hBua) (ihDef _ _ _ _ hd) hA)
                · cases hSt0
              | _ => cases hSt0
      | _ => cases hSt0
  · rename_i A1 B1 A2 B2
    cases hA : defEq Γ A1 A2 with | none => rw [hA] at hSt0; cases hSt0 | some sA =>
      rw [hA] at hSt0; cases sA with
      | sort u =>
        dsimp only at hSt0; split at hSt0
        · rename_i hBu
          cases hB : defEq (A1 :: Γ) B1 B2 with | none => rw [hB] at hSt0; cases hSt0 | some sB =>
            rw [hB] at hSt0; cases sB with
            | sort w =>
              dsimp only at hSt0; split at hSt0
              · rename_i hBw; injection hSt0 with hT; subst hT
                exact .forallEDF (Nat.le_of_ble_eq_true hBu) (Nat.le_of_ble_eq_true hBw)
                  (ihDef _ _ _ _ hA) (ihDef _ _ _ _ hB)
              · cases hSt0
            | _ => cases hSt0
        · cases hSt0
      | _ => cases hSt0
  · rename_i A1 b1 A2 b2
    cases hA : defEq Γ A1 A2 with | none => rw [hA] at hSt0; cases hSt0 | some sA =>
      rw [hA] at hSt0; cases sA with
      | sort u =>
        dsimp only at hSt0; split at hSt0
        · rename_i hBu
          cases hB : defEq (A1 :: Γ) b1 b2 with | none => rw [hB] at hSt0; cases hSt0 | some B =>
            rw [hB] at hSt0; injection hSt0 with hT; subst hT
            exact .lamDF (Nat.le_of_ble_eq_true hBu) (ihDef _ _ _ _ hA) (ihDef _ _ _ _ hB)
        · cases hSt0
      | _ => cases hSt0
  · cases hSt0

private theorem lpi_defEqEtaL_sound {budSub : VBudget} {env : Spec.VEnv} {U : Nat}
    {val : Nat → Nat}
    {inf : List V2LitExpr → V2LitExpr → Option V2LitExpr}
    {defEq : List V2LitExpr → V2LitExpr → V2LitExpr → Option V2LitExpr}
    {Γ : List V2LitExpr} {x1 x2 Tx : V2LitExpr}
    (ihInf : ∀ Γ' x T', inf Γ' x = some T' →
      HasTypeB (fun k => k ≤ 8) budSub env U val (Γ'.map V2LitExpr.toVExpr) x.toVExpr T'.toVExpr)
    (ihDef : ∀ Γ' a b T', defEq Γ' a b = some T' →
      IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ'.map V2LitExpr.toVExpr)
        a.toVExpr b.toVExpr T'.toVExpr)
    (hE : v2PiLpiDefEqEtaL val inf defEq Γ x1 x2 = some Tx) :
    IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
      x1.toVExpr x2.toVExpr Tx.toVExpr := by
  unfold v2PiLpiDefEqEtaL at hE
  cases x1 with
  | lam A body =>
    cases body with
    | app g arg =>
      cases arg with
      | bvar i =>
        cases i with
        | succ _ => cases hE
        | zero =>
          cases hu : v2LpiUnlift1? 0 g with
          | none => simp only [hu] at hE; cases hE
          | some g0 =>
            simp only [hu] at hE
            cases hA : inf Γ A with | none => rw [hA] at hE; cases hE | some sA =>
              rw [hA] at hE; cases sA with
              | sort u =>
                dsimp only at hE; split at hE
                · rename_i hBu
                  cases hd : defEq Γ g0 x2 with | none => rw [hd] at hE; cases hE | some tg =>
                    rw [hd] at hE; cases tg with
                    | forallE A' B =>
                      dsimp only at hE; split at hE
                      · rename_i hAA; injection hE with hT; subst hT
                        rcases (lpi_litExprEq_eq hAA).symm with rfl
                        have hLift : g0.toVExpr.liftN 1 0 = g.toVExpr :=
                          (lpi_liftN_toVExpr g0 1 0).symm.trans
                            (congrArg V2LitExpr.toVExpr (lpi_unlift1?_liftN 0 g g0 hu))
                        have hdg := ihDef _ _ _ _ hd
                        have hη : IsDefEqB (fun k => k ≤ 8) budSub env U val
                            (Γ.map V2LitExpr.toVExpr)
                            (.lam A.toVExpr (.app (g0.toVExpr.liftN 1 0) (.bvar 0)))
                            g0.toVExpr (.forallE A.toVExpr B.toVExpr) :=
                          .eta (Nat.le_of_ble_eq_true hBu) (.trans hdg (.symm hdg)) (ihInf _ _ _ hA)
                        rw [hLift] at hη; exact .trans hη hdg
                      · cases hE
                    | _ => cases hE
                · cases hE
              | _ => cases hE
      | _ => cases hE
    | _ => cases hE
  | _ => cases hE

/-! ## 3. Step Soundness (`lpi_step_sound`), Elaborator Soundness, & Public Theorems -/

private theorem lpi_step_sound {st : V2PiLpiSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {lkenvC : LkEnv} (hcl : env.Closed) (hSt : v2PiLpiSymTabInv st budSub env lkenvC)
    (U : Nat) (val : Nat → Nat) :
    ∀ fuel : Nat,
      (∀ Γ e T, (v2PiLpiStep st U val fuel).1 Γ e = some T →
        HasTypeB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr) e.toVExpr T.toVExpr ∧
        e.toVExpr.WF U Γ.length ∧
        e.toVExpr.hasConst (fun n => (env.constants n).isNone) = false) ∧
      (∀ Γ e e' T, (v2PiLpiStep st U val fuel).2.1 Γ e = some (e', T) →
        IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
          e.toVExpr e'.toVExpr T.toVExpr) ∧
      (∀ Γ e1 e2 T, (v2PiLpiStep st U val fuel).2.2 Γ e1 e2 = some T →
        IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
          e1.toVExpr e2.toVExpr T.toVExpr)
  | 0 => ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
  | f + 1 => by
    obtain ⟨ihInf, ihWhnf, ihDef⟩ := lpi_step_sound hcl hSt U val f
    have hTab := hSt.1
    have hChk : ∀ {Γ} {x y : V2LitExpr},
        v2LpiChkTy val (v2PiLpiStep st U val f).1 (v2PiLpiStep st U val f).2.2 Γ x y = true →
        HasTypeB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr) x.toVExpr y.toVExpr ∧
        x.toVExpr.WF U Γ.length ∧
        x.toVExpr.hasConst (fun n => (env.constants n).isNone) = false :=
      fun h => lpi_chkTy_sound ihInf ihDef h
    refine ⟨?_, ?_, ?_⟩
    -- 1. `infNext`
    · intro Γ e T h; unfold v2PiLpiStep at h; dsimp only at h
      cases e with
      | bvar i =>
        dsimp only at h
        cases hg : Γ[i]? with | none => rw [hg] at h; cases h | some A =>
          rw [hg] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          rw [lpi_liftN_toVExpr]
          exact ⟨.bvar (lpi_getElem?_to_vLookup Γ i A hg),
            ⟨trivial, (List.getElem?_eq_some_iff.mp hg).1⟩, rfl⟩
      | sort l =>
        dsimp only at h; split at h
        · rename_i hc; simp only [Bool.and_eq_true] at hc; injection h with hT; subst hT
          have hwf := lpi_vLevelWfB_iff U l hc.1
          exact ⟨.sortDF hwf hwf (VLevel.equiv_refl l) (Nat.le_of_ble_eq_true hc.2),
            ⟨hwf, trivial⟩, rfl⟩
        · cases h
      | const c ls =>
        dsimp only at h
        cases hs : v2PiLpiSpecialConst st.1 U val c ls with
        | some ty =>
          rw [hs] at h; injection h with hT; subst hT; exact lpi_specialConst_sound hSt hs
        | none =>
          rw [hs] at h
          cases hl : v2PiLitLookup st.2 c with | none => rw [hl] at h; cases h | some entry =>
            rcases entry with ⟨uvc, ok0, tyc, oval⟩; rw [hl] at h; dsimp only at h; split at h
            · rename_i hok; injection h with hT; subst hT
              obtain ⟨hLen, hWf, hMap⟩ := lpi_levelsOkAt_props hok
              obtain ⟨hC, hOk1, hOk0, _⟩ := hTab _ (lpi_lookup_mem hl)
              have hBudOk : budSub.okConst c (ls.map (VLevel.eval val)) :=
                hMap.elim (fun h1 => h1 ▸ hOk1) (fun ⟨h0, h2⟩ => h2 ▸ hOk0 h0)
              rw [lpi_instL_toVExpr]
              exact ⟨lpi_constB hC hLen hWf hBudOk, ⟨hWf, trivial⟩,
                by simp only [V2LitExpr.toVExpr, VExpr.hasConst]; rw [hC]; rfl⟩
            · cases h
      | natLit n =>
        dsimp only at h; split at h
        · rename_i hN; injection h with hT; subst hT
          obtain ⟨_, _, hZ, hokZ, hS, hokS⟩ := v2LitHasNatTab_props hTab hN
          exact ⟨v2Lit_trNatLit_hasTypeB hZ hS hokZ hokS n, trNatLit_wf U Γ.length n,
            lpi_trNatLit_hasConst (by simp [hZ]) (by simp [hS]) n⟩
        · cases h
      | strLit bs =>
        dsimp only at h; split at h
        · rename_i hS0; injection h with hT; subst hT
          obtain ⟨_, _, _, _, hZ, hokZ, hS, hokS, _, _, hCh, hokCh, hOfN, hokOfN, _, _,
            hNil, hokNil, hCons, hokCons, hOfL, hokOfL⟩ := v2LitHasStrTab_props hTab hS0
          exact ⟨v2Lit_trStrLit_hasTypeB hZ hS hCh hOfN hNil hCons hOfL
              hokZ hokS hokCh hokOfN hokNil hokCons hokOfL bs,
            trStrLit_wf U Γ.length bs,
            lpi_trStrLit_hasConst (by simp [hZ]) (by simp [hS]) (by simp [hCh])
              (by simp [hOfN]) (by simp [hNil]) (by simp [hCons]) (by simp [hOfL]) bs⟩
        · cases h
      | lam A b =>
        dsimp only at h
        cases hsA : (v2PiLpiStep st U val f).1 Γ A with
        | none => rw [hsA] at h; cases h
        | some sA =>
          rw [hsA] at h; cases sA with
          | sort u =>
            dsimp only at h; split at h
            · rename_i hBu
              cases hB : (v2PiLpiStep st U val f).1 (A :: Γ) b with
              | none => rw [hB] at h; cases h
              | some B =>
                rw [hB] at h; injection h with hT; subst hT
                obtain ⟨htA, hwfA, hhcA⟩ := ihInf Γ A (.sort u) hsA
                obtain ⟨htB, hwfB, hhcB⟩ := ihInf (A :: Γ) b B hB
                exact ⟨.lamDF (Nat.le_of_ble_eq_true hBu) htA htB,
                  ⟨⟨hwfA.1, hwfB.1⟩, ⟨hwfA.2, hwfB.2⟩⟩,
                  by simp [V2LitExpr.toVExpr, VExpr.hasConst, hhcA, hhcB]⟩
            · cases h
          | _ => cases h
      | forallE A B =>
        dsimp only at h
        cases hsA : (v2PiLpiStep st U val f).1 Γ A with
        | none => rw [hsA] at h; cases h
        | some sA =>
          rw [hsA] at h; cases sA with
          | sort u =>
            dsimp only at h; split at h
            · rename_i hBu
              cases hsB : (v2PiLpiStep st U val f).1 (A :: Γ) B with
              | none => rw [hsB] at h; cases h
              | some sB =>
                rw [hsB] at h; cases sB with
                | sort w =>
                  dsimp only at h; split at h
                  · rename_i hBw; injection h with hT; subst hT
                    obtain ⟨htA, hwfA, hhcA⟩ := ihInf Γ A (.sort u) hsA
                    obtain ⟨htB, hwfB, hhcB⟩ := ihInf (A :: Γ) B (.sort w) hsB
                    exact ⟨.forallEDF (Nat.le_of_ble_eq_true hBu) (Nat.le_of_ble_eq_true hBw)
                        htA htB, ⟨⟨hwfA.1, hwfB.1⟩, ⟨hwfA.2, hwfB.2⟩⟩,
                      by simp [V2LitExpr.toVExpr, VExpr.hasConst, hhcA, hhcB]⟩
                  · cases h
                | _ => cases h
            · cases h
          | _ => cases h
      | app g a =>
        dsimp only at h
        cases htg : (v2PiLpiStep st U val f).1 Γ g with
        | none => rw [htg] at h; cases h
        | some tg =>
          rw [htg] at h; obtain ⟨htG0, hwfG, hhcG⟩ := ihInf Γ g tg htg
          cases tg with
          | forallE A B =>
            dsimp only at h; split at h
            · rename_i hck; injection h with hT; subst hT
              obtain ⟨htA, hwfA, hhcA⟩ := hChk hck; rw [lpi_inst_toVExpr]
              exact ⟨.appDF htG0 htA, ⟨⟨hwfG.1, hwfA.1⟩, ⟨hwfG.2, hwfA.2⟩⟩,
                by simp [V2LitExpr.toVExpr, VExpr.hasConst, hhcG, hhcA]⟩
            · cases h
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ | natLit _ | strLit _ =>
            dsimp only at h
            cases hw : (v2PiLpiStep st U val f).2.1 Γ _ with
            | none => rw [hw] at h; cases h
            | some p =>
              rcases p with ⟨e', te'⟩; rw [hw] at h; cases e' with
              | forallE A B =>
                cases te' with
                | sort u =>
                  dsimp only at h; split at h
                  · rename_i hc; simp only [Bool.and_eq_true] at hc; injection h with hT; subst hT
                    obtain ⟨htA, hwfA, hhcA⟩ := hChk hc.2; rw [lpi_inst_toVExpr]
                    exact ⟨.appDF (.defeq (Nat.le_of_ble_eq_true hc.1) (ihWhnf _ _ _ _ hw) htG0)
                        htA, ⟨⟨hwfG.1, hwfA.1⟩, ⟨hwfG.2, hwfA.2⟩⟩,
                      by simp [V2LitExpr.toVExpr, VExpr.hasConst, hhcG, hhcA]⟩
                  · cases h
                | _ => cases h
              | _ => cases h
    -- 2. `whnfNext`
    · intro Γ e e' T h; unfold v2PiLpiStep at h; dsimp only at h
      cases e with
      | const c ls =>
        dsimp only at h
        cases hl : v2PiLitLookup st.2 c with | none => rw [hl] at h; cases h | some entry =>
          rcases entry with ⟨uvc, ok0, tyc, oval⟩; rw [hl] at h; cases oval with
          | none => cases h
          | some valc =>
            dsimp only at h; split at h
            · rename_i hok; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hLen, hWf, hMap⟩ := lpi_levelsOkAt_props hok
              obtain ⟨_, _, _, hDef⟩ := hTab _ (lpi_lookup_mem hl)
              obtain ⟨hDf, hOk1, hOk0⟩ := hDef valc rfl
              have hBudOk : budSub.okDefEq
                  ⟨uvc, .const c (VLevel.params uvc), valc.toVExpr, tyc.toVExpr⟩
                  (ls.map (VLevel.eval val)) :=
                hMap.elim (fun h1 => h1 ▸ hOk1) (fun ⟨h0, h2⟩ => h2 ▸ hOk0 h0)
              have hEx := IsDefEqB.extra (InBound := fun k => k ≤ 8)
                (Γ := Γ.map V2LitExpr.toVExpr) (ls := ls) hDf hLen hWf hBudOk
              rw [lpi_instL_toVExpr, lpi_instL_toVExpr]
              rwa [lpi_vExpr_instL_params uvc ls hLen c] at hEx
            · cases h
      | app g a =>
        cases g with
        | lam A b =>
          dsimp only at h
          cases hsA : (v2PiLpiStep st U val f).1 Γ A with
          | none => rw [hsA] at h; cases h
          | some sA =>
            rw [hsA] at h; cases sA with
            | sort u =>
              dsimp only at h; split at h
              · rename_i hBu
                cases hB : (v2PiLpiStep st U val f).1 (A :: Γ) b with
                | none => rw [hB] at h; cases h
                | some B =>
                  rw [hB] at h; dsimp only at h; split at h
                  · rename_i hck; simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩; rw [lpi_inst_toVExpr, lpi_inst_toVExpr]
                    exact .beta (Nat.le_of_ble_eq_true hBu) (ihInf Γ A (.sort u) hsA).1
                      (ihInf (A :: Γ) b B hB).1 (hChk hck).1
                  · cases h
              · cases h
            | _ => cases h
        | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ | natLit _ | strLit _ =>
          dsimp only at h
          cases hI : v2PiLpiWhnfIota st.1 U val (v2PiLpiStep st U val f).1
              (v2PiLpiStep st U val f).2.2 Γ _ with
          | some res =>
            rw [hI] at h; injection h with hE; subst hE
            exact lpi_whnfIota_sound hcl hSt ihInf ihDef hI
          | none =>
            rw [hI] at h
            have hRecArg : ∀ {g0 : V2LitExpr},
                (if v2LpiIsRecHead st.1 g0 = true then
                  match (v2PiLpiStep st U val f).1 Γ g0 with
                  | some (.forallE A B) =>
                    match (v2PiLpiStep st U val f).2.1 Γ a with
                    | some (a', ta) =>
                      if v2LitExprEq ta A = true then some (.app g0 a', B.inst a 0)
                      else match (v2PiLpiStep st U val f).2.2 Γ ta A with
                        | some (.sort ua) =>
                          if Nat.ble (ua.eval val) 8 = true then some (.app g0 a', B.inst a 0)
                          else none
                        | _ => none
                    | none => none
                  | _ => none
                else none) = some (e', T) →
                IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
                  (.app g0.toVExpr a.toVExpr) e'.toVExpr T.toVExpr := by
              intro g0 hr
              by_cases hrh : v2LpiIsRecHead st.1 g0 = true
              · rw [ite_eq_left hrh] at hr
                cases hig : (v2PiLpiStep st U val f).1 Γ g0 with
                | none => rw [hig] at hr; cases hr
                | some tg =>
                  rw [hig] at hr; cases tg with
                  | forallE A B =>
                    cases hwa : (v2PiLpiStep st U val f).2.1 Γ a with
                    | none => rw [hwa] at hr; cases hr
                    | some pa =>
                      rcases pa with ⟨a', ta⟩; rw [hwa] at hr; dsimp only at hr
                      by_cases he : v2LitExprEq ta A = true
                      · rw [ite_eq_left he] at hr
                        simp only [Option.some.injEq, Prod.mk.injEq] at hr
                        rcases hr with ⟨rfl, rfl⟩
                        rw [lpi_inst_toVExpr]
                        exact .appDF (ihInf _ _ _ hig).1
                          ((lpi_litExprEq_eq he) ▸ ihWhnf _ _ _ _ hwa)
                      · rw [ite_eq_right he] at hr
                        cases hd : (v2PiLpiStep st U val f).2.2 Γ ta A with
                        | none => rw [hd] at hr; cases hr
                        | some td =>
                          rw [hd] at hr; cases td with
                          | sort ua =>
                            dsimp only at hr; split at hr
                            · rename_i hBua; simp only [Option.some.injEq, Prod.mk.injEq] at hr
                              rcases hr with ⟨rfl, rfl⟩; rw [lpi_inst_toVExpr]
                              exact .appDF (ihInf _ _ _ hig).1
                                (.defeq (Nat.le_of_ble_eq_true hBua) (ihDef _ _ _ _ hd)
                                  (ihWhnf _ _ _ _ hwa))
                            · cases hr
                          | _ => cases hr
                  | _ => cases hr
              · rw [ite_eq_right hrh] at hr; cases hr
            cases hg : (v2PiLpiStep st U val f).2.1 Γ _ with
            | some p =>
              rcases p with ⟨g', tg⟩; rw [hg] at h; cases tg with
              | forallE A B =>
                dsimp only at h; split at h
                · rename_i hck; simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩; rw [lpi_inst_toVExpr]
                  exact .appDF (ihWhnf _ _ _ _ hg) (hChk hck).1
                · cases h
              | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ | natLit _ | strLit _ =>
                exact hRecArg h
            | none => rw [hg] at h; exact hRecArg h
      | bvar _ | sort _ | lam _ _ | forallE _ _ | natLit _ | strLit _ => cases h
    -- 3. `defEqNext`
    · intro Γ e1 e2 T h; unfold v2PiLpiStep at h; dsimp only at h
      have hStepR : ∀ {hr : (match (v2PiLpiStep st U val f).2.1 Γ e2 with
          | some (e2', T2) =>
            match (v2PiLpiStep st U val f).2.2 Γ e1 e2' with
            | some T1 => if v2LitExprEq T2 T1 then some T1
              else match (v2PiLpiStep st U val f).2.2 Γ T2 T1 with
                | some (.sort u) => if Nat.ble (u.eval val) 8 then some T1 else none | _ => none
            | none => none
          | none => none) = some T},
          IsDefEqB (fun k => k ≤ 8) budSub env U val (Γ.map V2LitExpr.toVExpr)
            e1.toVExpr e2.toVExpr T.toVExpr := by
        intro hr
        cases hw : (v2PiLpiStep st U val f).2.1 Γ e2 with
        | none => rw [hw] at hr; cases hr
        | some p =>
          rcases p with ⟨e2', T2⟩; rw [hw] at hr; dsimp only at hr
          cases hd : (v2PiLpiStep st U val f).2.2 Γ e1 e2' with
          | none => rw [hd] at hr; cases hr
          | some T1 =>
            rw [hd] at hr; dsimp only at hr
            by_cases hEqT : v2LitExprEq T2 T1 = true
            · rw [ite_eq_left hEqT] at hr; injection hr with hT; subst hT
              exact .trans (ihDef _ _ _ _ hd) (.symm ((lpi_litExprEq_eq hEqT) ▸ ihWhnf _ _ _ _ hw))
            · rw [ite_eq_right hEqT] at hr
              cases hdt : (v2PiLpiStep st U val f).2.2 Γ T2 T1 with
              | none => rw [hdt] at hr; cases hr
              | some td =>
                rw [hdt] at hr; cases td with
                | sort u =>
                  dsimp only at hr; split at hr
                  · rename_i hBu; injection hr with hT; subst hT
                    exact .trans (ihDef _ _ _ _ hd) (.symm (.defeq (Nat.le_of_ble_eq_true hBu)
                      (ihDef _ _ _ _ hdt) (ihWhnf _ _ _ _ hw)))
                  · cases hr
                | _ => cases hr
      by_cases hEq : v2LitExprEq e1 e2 = true
      · rw [ite_eq_left hEq] at h; rw [lpi_litExprEq_eq hEq] at h ⊢; exact (ihInf Γ e2 T h).1
      · rw [ite_eq_right hEq] at h
        cases hS : v2PiLpiDefEqStruct st.2 U val (v2PiLpiStep st U val f).2.2 Γ e1 e2 with
        | some Ts =>
          rw [hS] at h; injection h with hT; subst hT
          exact lpi_defEqStruct_sound hTab ihDef hS
        | none =>
          rw [hS] at h
          cases hEL : v2PiLpiDefEqEtaL val (v2PiLpiStep st U val f).1
              (v2PiLpiStep st U val f).2.2 Γ e1 e2 with
          | some Te =>
            rw [hEL] at h; injection h with hT; subst hT
            exact lpi_defEqEtaL_sound (fun _ _ _ hi => (ihInf _ _ _ hi).1) ihDef hEL
          | none =>
            rw [hEL] at h
            cases hER : v2PiLpiDefEqEtaL val (v2PiLpiStep st U val f).1
                (v2PiLpiStep st U val f).2.2 Γ e2 e1 with
            | some Te =>
              rw [hER] at h; injection h with hT; subst hT
              exact .symm (lpi_defEqEtaL_sound (fun _ _ _ hi => (ihInf _ _ _ hi).1) ihDef hER)
            | none =>
              rw [hER] at h
              cases hw1 : (v2PiLpiStep st U val f).2.1 Γ e1 with
              | some p1 =>
                rcases p1 with ⟨e1', T1⟩; rw [hw1] at h; dsimp only at h
                cases hd1 : (v2PiLpiStep st U val f).2.2 Γ e1' e2 with
                | some T2 =>
                  rw [hd1] at h; dsimp only at h
                  by_cases hEqT : v2LitExprEq T1 T2 = true
                  · rw [ite_eq_left hEqT] at h; injection h with hT; subst hT
                    exact .trans ((lpi_litExprEq_eq hEqT) ▸ ihWhnf _ _ _ _ hw1) (ihDef _ _ _ _ hd1)
                  · rw [ite_eq_right hEqT] at h
                    cases hdt : (v2PiLpiStep st U val f).2.2 Γ T1 T2 with
                    | none => rw [hdt] at h; cases h
                    | some td =>
                      rw [hdt] at h; cases td with
                      | sort u =>
                        dsimp only at h; split at h
                        · rename_i hBu; injection h with hT; subst hT
                          exact .trans (.defeq (Nat.le_of_ble_eq_true hBu) (ihDef _ _ _ _ hdt)
                            (ihWhnf _ _ _ _ hw1)) (ihDef _ _ _ _ hd1)
                        · cases h
                      | _ => cases h
                | none => rw [hd1] at h; exact hStepR (hr := h)
              | none =>
                rw [hw1] at h
                cases hw2 : (v2PiLpiStep st U val f).2.1 Γ e2 with
                | some p2 =>
                  have hr : (match (v2PiLpiStep st U val f).2.1 Γ e2 with
                      | some (e2', T2) =>
                        match (v2PiLpiStep st U val f).2.2 Γ e1 e2' with
                        | some T1 => if v2LitExprEq T2 T1 then some T1
                          else match (v2PiLpiStep st U val f).2.2 Γ T2 T1 with
                            | some (.sort u) => if Nat.ble (u.eval val) 8 then some T1 else none
                            | _ => none
                        | none => none
                      | none => none) = some T := by
                    rw [hw2] at h ⊢; exact h
                  exact hStepR (hr := hr)
                | none =>
                  rw [hw2] at h; dsimp only at h
                  cases ht1 : (v2PiLpiStep st U val f).1 Γ e1 with
                  | none => rw [ht1] at h; cases h
                  | some t1 =>
                    rw [ht1] at h; dsimp only at h
                    cases hs1 : (v2PiLpiStep st U val f).1 Γ t1 with
                    | none => rw [hs1] at h; cases h
                    | some s1 =>
                      rw [hs1] at h; cases s1 with
                      | sort u1 =>
                        dsimp only at h; split at h
                        · rename_i hc; simp only [Bool.and_eq_true] at hc
                          injection h with hT; subst hT
                          have hu1Wf := lpi_vLevelWfB_iff U u1 hc.1.1
                          have hu1Eq := lpi_vLevelEquivB_equiv hc.1.2
                          have hu1Eval : u1.eval val = 0 := hu1Eq val
                          have hp : HasTypeB (fun k => k ≤ 8) budSub env U val
                              (Γ.map V2LitExpr.toVExpr) t1.toVExpr (.sort .zero) :=
                            .defeq (by simp [VLevel.eval, hu1Eval])
                              (.sortDF hu1Wf trivial hu1Eq (by omega)) (ihInf _ _ _ hs1).1
                          exact .proofIrrel hp (ihInf _ _ _ ht1).1 (hChk hc.2).1
                        · cases h
                      | _ => cases h

private theorem lpi_lCtx_toVCtx : ∀ Δ : V2PiLpiLCtx,
    (v2LpiLCtxToVLCtx Δ).toVCtx = (v2LpiLCtxToVCtx Δ).map V2LitExpr.toVExpr
  | [] => rfl
  | (_, none) :: rest => by
    dsimp only [v2LpiLCtxToVLCtx, v2LpiLCtxToVCtx, VLCtx.pushLam, VLCtx.toVCtx, vLCtxToVCtx,
      List.map_cons]
    exact congrArg (List.cons _) (lpi_lCtx_toVCtx rest)
  | (_, some _) :: rest => by
    dsimp only [v2LpiLCtxToVLCtx, v2LpiLCtxToVCtx, VLCtx.pushLet, VLCtx.toVCtx, vLCtxToVCtx]
    exact lpi_lCtx_toVCtx rest

private theorem lpi_lCtx_lookupBVar : ∀ (Δ : V2PiLpiLCtx) (i : Nat),
    (v2LpiLCtxToVLCtx Δ).lookupBVar i = (v2LpiLCtxLookupBVar Δ i).map V2LitExpr.toVExpr
  | [], _ => rfl
  | (_, none) :: _, 0 => rfl
  | (_, some _) :: _, 0 => rfl
  | (_, none) :: rest, i + 1 => by
    simp only [v2LpiLCtxToVLCtx, VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar,
      v2LpiLCtxLookupBVar]
    have ih := lpi_lCtx_lookupBVar rest i; unfold VLCtx.lookupBVar at ih; rw [ih]
    cases v2LpiLCtxLookupBVar rest i with | none => rfl | some e => simp [lpi_liftN_toVExpr]
  | (_, some _) :: rest, i + 1 => lpi_lCtx_lookupBVar rest i

private theorem lpi_lookupParamIdx_eq : ∀ (lps : List LkName) (nm : LkName),
    UnivV2PostIndTc.v2PiLookupParamIdx lps nm = lkLookupParamIdx lps nm
  | [], _ => rfl
  | a :: rest, nm => by
    unfold UnivV2PostIndTc.v2PiLookupParamIdx lkLookupParamIdx
    cases h : v2All5ZeroHypNameEq a nm with
    | true => rw [v2All5ZeroHypNameEq_eq h]; simp
    | false =>
      have hNe : a ≠ nm := fun hEq => by
        subst hEq
        have hRefl : ∀ n, v2All5ZeroHypNameEq n n = true := by
          intro n; induction n with
          | anonymous => rfl
          | str _ _ ih => simp [v2All5ZeroHypNameEq, ih]
          | num _ _ ih => simp [v2All5ZeroHypNameEq, ih]
        rw [hRefl] at h; cases h
      simp [beq_eq_false_iff_ne.mpr hNe, lpi_lookupParamIdx_eq rest nm]

private theorem lpi_lkLevelToVLevel_eq (lps : List LkName) :
    ∀ l : LkLevel, v2PiLkLevelToVLevel lps l = lkLevelToVLevel lps l
  | .zero => rfl
  | .succ l => by simp [v2PiLkLevelToVLevel, lkLevelToVLevel, lpi_lkLevelToVLevel_eq lps l]
  | .max a b => by
    simp only [v2PiLkLevelToVLevel, lkLevelToVLevel, lpi_lkLevelToVLevel_eq lps a,
      lpi_lkLevelToVLevel_eq lps b]
    cases lkLevelToVLevel lps a <;> cases lkLevelToVLevel lps b <;> rfl
  | .imax a b => by
    simp only [v2PiLkLevelToVLevel, lkLevelToVLevel, lpi_lkLevelToVLevel_eq lps a,
      lpi_lkLevelToVLevel_eq lps b]
    cases lkLevelToVLevel lps a <;> cases lkLevelToVLevel lps b <;> rfl
  | .param nm => by simp [v2PiLkLevelToVLevel, lkLevelToVLevel, lpi_lookupParamIdx_eq lps nm]
  | .mvar _ => rfl

private theorem lpi_lkLevelsToVLevels_eq (lps : List LkName) :
    ∀ ls : List LkLevel, v2PiLkLevelsToVLevels lps ls = lkLevelsToVLevels lps ls
  | [] => rfl
  | l :: rest => by
    simp only [v2PiLkLevelsToVLevels, lkLevelsToVLevels, lpi_lkLevelToVLevel_eq lps l,
      lpi_lkLevelsToVLevels_eq lps rest]
    cases lkLevelToVLevel lps l <;> cases lkLevelsToVLevels lps rest <;> rfl

private theorem lpi_elab_sound {st : V2PiLpiSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {lkenvC : LkEnv} {lps : List LkName} {val : Nat → Nat} {fuel : Nat}
    (hcl : env.Closed) (hSt : v2PiLpiSymTabInv st budSub env lkenvC) :
    ∀ {Δ : V2PiLpiLCtx} {e : LkExpr} {e' : V2LitExpr},
      v2PiLpiElab st lps val fuel Δ e = some e' →
      TrExprS env lkenvC lps (v2LpiLCtxToVLCtx Δ) e e'.toVExpr
  | Δ, .bvar i, e', h => by
    unfold v2PiLpiElab at h; exact .bvar (by rw [lpi_lCtx_lookupBVar, h]; rfl)
  | _, .sort l, e', h => by
    unfold v2PiLpiElab at h
    cases hl : v2PiLkLevelToVLevel lps l with | none => rw [hl] at h; cases h | some l' =>
      rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact .sort (lpi_lkLevelToVLevel_eq lps l ▸ hl)
  | _, .const nm ls, e', h => by
    unfold v2PiLpiElab at h
    cases hls : v2PiLkLevelsToVLevels lps ls with | none => rw [hls] at h; cases h | some ls' =>
      rw [hls] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact .const (lpi_lkLevelsToVLevels_eq lps ls ▸ hls)
  | Δ, .app f a, e', h => by
    unfold v2PiLpiElab at h
    cases hf : v2PiLpiElab st lps val fuel Δ f with | none => rw [hf] at h; cases h | some f' =>
      cases ha : v2PiLpiElab st lps val fuel Δ a with
      | none => rw [hf, ha] at h; cases h
      | some a' =>
        rw [hf, ha] at h; injection h with hE; subst hE
        exact .app (lpi_elab_sound hcl hSt hf) (lpi_elab_sound hcl hSt ha)
  | Δ, .lam _ d b _, e', h => by
    unfold v2PiLpiElab at h
    cases hd : v2PiLpiElab st lps val fuel Δ d with | none => rw [hd] at h; cases h | some d' =>
      rw [hd] at h; dsimp only at h
      cases hb : v2PiLpiElab st lps val fuel ((d', none) :: Δ) b with
      | none => rw [hb] at h; cases h
      | some b' =>
        rw [hb] at h; injection h with hE; subst hE
        exact .lam (lpi_elab_sound hcl hSt hd) (lpi_elab_sound hcl hSt hb)
  | Δ, .forallE _ d b _, e', h => by
    unfold v2PiLpiElab at h
    cases hd : v2PiLpiElab st lps val fuel Δ d with | none => rw [hd] at h; cases h | some d' =>
      rw [hd] at h; dsimp only at h
      cases hb : v2PiLpiElab st lps val fuel ((d', none) :: Δ) b with
      | none => rw [hb] at h; cases h
      | some b' =>
        rw [hb] at h; injection h with hE; subst hE
        exact .forallE (lpi_elab_sound hcl hSt hd) (lpi_elab_sound hcl hSt hb)
  | _, .lit (.natVal n), e', h => by
    unfold v2PiLpiElab at h; injection h with hE; subst hE; exact .lit
  | _, .lit (.strVal bs), e', h => by
    unfold v2PiLpiElab at h; injection h with hE; subst hE; exact .lit
  | Δ, .letE _ ty v body _, e', h => by
    unfold v2PiLpiElab at h
    cases hty : v2PiLpiElab st lps val fuel Δ ty with | none => rw [hty] at h; cases h | some ty' =>
      cases hv : v2PiLpiElab st lps val fuel Δ v with
      | none => rw [hty, hv] at h; cases h
      | some v' =>
        rw [hty, hv] at h; dsimp only at h
        cases hIT : (v2PiLpiStep st lps.length val fuel).1 (v2LpiLCtxToVCtx Δ) ty' with
        | none => rw [hIT] at h; cases h
        | some sT =>
          rw [hIT] at h; cases sT with
          | sort u =>
            dsimp only at h; split at h
            · rename_i hc; simp only [Bool.and_eq_true] at hc
              obtain ⟨hInf, _, hDef⟩ := lpi_step_sound hcl hSt lps.length val fuel
              have hTyH := (hInf _ _ _ hIT).1.toIsDefEq
              have hValH := (lpi_chkTy_sound hInf hDef hc.2).1.toIsDefEq
              rw [← lpi_lCtx_toVCtx] at hTyH hValH
              exact .letE (lpi_elab_sound hcl hSt hty) (lpi_elab_sound hcl hSt hv) hTyH hValH
                (lpi_elab_sound hcl hSt h)
            · cases h
          | _ => cases h
  | Δ, .proj sname idx e, e', h => by
    unfold v2PiLpiElab at h; split at h
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      have hNm := v2All5ZeroHypNameEq_eq hc.1.2; have hIdx := Nat.eq_of_beq_eq_true hc.2
      subst hNm hIdx
      cases he : v2PiLpiElab st lps val fuel Δ e with | none => rw [he] at h; cases h | some e0 =>
        rw [he] at h; dsimp only at h; split at h
        · rename_i hck; injection h with hE; subst hE
          obtain ⟨hInf, _, hDef⟩ := lpi_step_sound hcl hSt lps.length val fuel
          have hETy := (lpi_chkTy_sound hInf hDef hck).1.toIsDefEq
          rw [← lpi_lCtx_toVCtx] at hETy
          obtain ⟨hNatC, hBAC, hMkC, hRecC, _, _, _, _, _, hLk⟩ := hSt.2.2.2.1 hc.1.1
          exact .proj (lpi_elab_sound hcl hSt he) hETy
            (v2Lpi_ba_trProj hNatC hBAC hMkC hRecC hLk hETy)
        · cases h
    · cases h
  | _, .fvar _, _, h | _, .mvar _, _, h | _, .mdata _ _, _, h => by cases h

private theorem lpi_elab_det {st : V2PiLpiSymTab} {lps : List LkName} {val1 val2 : Nat → Nat}
    {fuel : Nat} : ∀ {Δ : V2PiLpiLCtx} {e : LkExpr} {e1 e2 : V2LitExpr},
      v2PiLpiElab st lps val1 fuel Δ e = some e1 →
      v2PiLpiElab st lps val2 fuel Δ e = some e2 → e1 = e2
  | _, .bvar _, _, _, h1, h2 => by
    unfold v2PiLpiElab at h1 h2; rw [h1] at h2; exact Option.some.inj h2
  | _, .sort _, _, _, h1, h2 => by
    unfold v2PiLpiElab at h1 h2; rw [h1] at h2; exact Option.some.inj h2
  | _, .const _ _, _, _, h1, h2 => by
    unfold v2PiLpiElab at h1 h2; rw [h1] at h2; exact Option.some.inj h2
  | Δ, .app f a, _, _, h1, h2 => by
    unfold v2PiLpiElab at h1 h2
    cases hf1 : v2PiLpiElab st lps val1 fuel Δ f with
    | none => rw [hf1] at h1; cases h1
    | some f1 =>
    cases ha1 : v2PiLpiElab st lps val1 fuel Δ a with
    | none => rw [hf1, ha1] at h1; cases h1
    | some a1 =>
    cases hf2 : v2PiLpiElab st lps val2 fuel Δ f with
    | none => rw [hf2] at h2; cases h2
    | some f2 =>
    cases ha2 : v2PiLpiElab st lps val2 fuel Δ a with
    | none => rw [hf2, ha2] at h2; cases h2
    | some a2 =>
    rw [hf1, ha1] at h1; rw [hf2, ha2] at h2
    injection h1 with h1; injection h2 with h2; subst h1 h2
    rw [lpi_elab_det hf1 hf2, lpi_elab_det ha1 ha2]
  | Δ, .lam _ d b _, _, _, h1, h2 => by
    unfold v2PiLpiElab at h1 h2
    cases hd1 : v2PiLpiElab st lps val1 fuel Δ d with
    | none => rw [hd1] at h1; cases h1
    | some d1 =>
    cases hd2 : v2PiLpiElab st lps val2 fuel Δ d with
    | none => rw [hd2] at h2; cases h2
    | some d2 =>
    have hdeq := lpi_elab_det hd1 hd2; subst hdeq
    rw [hd1] at h1; rw [hd2] at h2; dsimp only at h1 h2
    cases hb1 : v2PiLpiElab st lps val1 fuel ((d1, none) :: Δ) b with
    | none => rw [hb1] at h1; cases h1
    | some b1 =>
      cases hb2 : v2PiLpiElab st lps val2 fuel ((d1, none) :: Δ) b with
      | none => rw [hb2] at h2; cases h2
      | some b2 =>
        rw [hb1] at h1; rw [hb2] at h2; injection h1 with h1; injection h2 with h2; subst h1 h2
        rw [lpi_elab_det hb1 hb2]
  | Δ, .forallE _ d b _, _, _, h1, h2 => by
    unfold v2PiLpiElab at h1 h2
    cases hd1 : v2PiLpiElab st lps val1 fuel Δ d with
    | none => rw [hd1] at h1; cases h1
    | some d1 =>
    cases hd2 : v2PiLpiElab st lps val2 fuel Δ d with
    | none => rw [hd2] at h2; cases h2
    | some d2 =>
    have hdeq := lpi_elab_det hd1 hd2; subst hdeq
    rw [hd1] at h1; rw [hd2] at h2; dsimp only at h1 h2
    cases hb1 : v2PiLpiElab st lps val1 fuel ((d1, none) :: Δ) b with
    | none => rw [hb1] at h1; cases h1
    | some b1 =>
      cases hb2 : v2PiLpiElab st lps val2 fuel ((d1, none) :: Δ) b with
      | none => rw [hb2] at h2; cases h2
      | some b2 =>
        rw [hb1] at h1; rw [hb2] at h2; injection h1 with h1; injection h2 with h2; subst h1 h2
        rw [lpi_elab_det hb1 hb2]
  | _, .lit (.natVal _), _, _, h1, h2 => by
    unfold v2PiLpiElab at h1 h2; rw [h1] at h2; exact Option.some.inj h2
  | _, .lit (.strVal _), _, _, h1, h2 => by
    unfold v2PiLpiElab at h1 h2; rw [h1] at h2; exact Option.some.inj h2
  | Δ, .letE _ ty v body _, _, _, h1, h2 => by
    unfold v2PiLpiElab at h1 h2
    cases ht1 : v2PiLpiElab st lps val1 fuel Δ ty with
    | none => rw [ht1] at h1; cases h1
    | some t1 =>
    cases hv1 : v2PiLpiElab st lps val1 fuel Δ v with
    | none => rw [ht1, hv1] at h1; cases h1
    | some v1 =>
    cases ht2 : v2PiLpiElab st lps val2 fuel Δ ty with
    | none => rw [ht2] at h2; cases h2
    | some t2 =>
    cases hv2 : v2PiLpiElab st lps val2 fuel Δ v with
    | none => rw [ht2, hv2] at h2; cases h2
    | some v2 =>
    have hteq := lpi_elab_det ht1 ht2; have hveq := lpi_elab_det hv1 hv2; subst hteq hveq
    rw [ht1, hv1] at h1; rw [ht2, hv2] at h2; dsimp only at h1 h2
    split at h1 <;> (try cases h1); split at h1 <;> (try cases h1)
    split at h2 <;> (try cases h2); split at h2 <;> (try cases h2)
    exact lpi_elab_det h1 h2
  | Δ, .proj sname idx e, _, _, h1, h2 => by
    unfold v2PiLpiElab at h1 h2
    by_cases hc : (st.1.2.2.1 && v2All5ZeroHypNameEq sname (lkStrName1 "ByteArray") &&
        Nat.beq idx 0) = true
    · rw [ite_eq_left hc] at h1 h2
      cases he1 : v2PiLpiElab st lps val1 fuel Δ e with
      | none => rw [he1] at h1; cases h1
      | some ex1 =>
      cases he2 : v2PiLpiElab st lps val2 fuel Δ e with
      | none => rw [he2] at h2; cases h2
      | some ex2 =>
      have heeq := lpi_elab_det he1 he2; subst heeq
      rw [he1] at h1; rw [he2] at h2; dsimp only at h1 h2
      by_cases hk1 : v2LpiChkTy val1 (v2PiLpiStep st lps.length val1 fuel).1
          (v2PiLpiStep st lps.length val1 fuel).2.2 (v2LpiLCtxToVCtx Δ) ex1
          (.const vNameByteArray []) = true
      · rw [ite_eq_left hk1] at h1
        by_cases hk2 : v2LpiChkTy val2 (v2PiLpiStep st lps.length val2 fuel).1
            (v2PiLpiStep st lps.length val2 fuel).2.2 (v2LpiLCtxToVCtx Δ) ex1
            (.const vNameByteArray []) = true
        · rw [ite_eq_left hk2] at h2; exact (Option.some.inj h1).symm.trans (Option.some.inj h2)
        · rw [ite_eq_right hk2] at h2; cases h2
      · rw [ite_eq_right hk1] at h1; cases h1
    · rw [ite_eq_right hc] at h1; cases h1
  | _, .fvar _, _, _, h1, _ | _, .mvar _, _, _, h1, _ | _, .mdata _ _, _, _, h1, _ => by cases h1

private theorem lpi_namesNodup_nodup : ∀ {lps : List LkName}, v2PiNamesNodup lps = true → lps.Nodup
  | [], _ => .nil
  | a :: rest, h => by
    simp only [v2PiNamesNodup, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, lpi_namesNodup_nodup h.2⟩
    have hEq := h.1 a hm
    have hRefl : ∀ n, v2All5ZeroHypNameEq n n = true := by
      intro n; induction n with
      | anonymous => rfl
      | str _ _ ih => simp [v2All5ZeroHypNameEq, ih]
      | num _ _ ih => simp [v2All5ZeroHypNameEq, ih]
    rw [hRefl] at hEq; cases hEq

private theorem lpi_isSafeDef_eq : ∀ {s : LkDefSafety}, v2PiIsSafeDef s = true → s = .safeDef
  | .safeDef, _ => rfl | .unsafeDef, h => by cases h | .partialDef, h => by cases h

public section

theorem v2PiLpiCheckDeclAt_sound {st : V2PiLpiSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {lkenvC : LkEnv} {val : Nat → Nat} {fuel : Nat} {d : LkDecl}
    (hcl : env.Closed) (hSt : v2PiLpiSymTabInv st budSub env lkenvC)
    (hChk : v2PiLpiCheckDeclAt st val fuel d = true) :
    (∃ dv ty' val', d = .defnDecl dv ∧ dv.safety = .safeDef ∧
      dv.toConstantVal.levelParams.Nodup ∧
      v2PiLpiElab st dv.toConstantVal.levelParams val fuel [] dv.toConstantVal.type = some ty' ∧
      v2PiLpiElab st dv.toConstantVal.levelParams val fuel [] dv.value = some val' ∧
      TrExprS env lkenvC dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty'.toVExpr ∧
      TrExprS env lkenvC dv.toConstantVal.levelParams .empty dv.value val'.toVExpr ∧
      ty'.toVExpr.WF dv.toConstantVal.levelParams.length 0 ∧
      val'.toVExpr.WF dv.toConstantVal.levelParams.length 0 ∧
      ty'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      val'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      HasTypeB (fun k => k ≤ 8) budSub env dv.toConstantVal.levelParams.length val []
        val'.toVExpr ty'.toVExpr) ∨
    (∃ tv ty' val', d = .thmDecl tv ∧
      tv.toConstantVal.levelParams.Nodup ∧
      v2PiLpiElab st tv.toConstantVal.levelParams val fuel [] tv.toConstantVal.type = some ty' ∧
      v2PiLpiElab st tv.toConstantVal.levelParams val fuel [] tv.value = some val' ∧
      TrExprS env lkenvC tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty'.toVExpr ∧
      TrExprS env lkenvC tv.toConstantVal.levelParams .empty tv.value val'.toVExpr ∧
      ty'.toVExpr.WF tv.toConstantVal.levelParams.length 0 ∧
      val'.toVExpr.WF tv.toConstantVal.levelParams.length 0 ∧
      ty'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      val'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      HasTypeB (fun k => k ≤ 8) budSub env tv.toConstantVal.levelParams.length val []
        val'.toVExpr ty'.toVExpr) := by
  have hClose : ∀ (lps : List LkName) (tyE valE : LkExpr),
      (match v2PiLpiElab st lps val fuel [] tyE, v2PiLpiElab st lps val fuel [] valE with
       | some ty', some val' =>
         let step := v2PiLpiStep st lps.length val fuel
         match step.1 [] ty' with
         | some (.sort u) => Nat.ble (u.eval val) 8 && v2LpiChkTy val step.1 step.2.2 [] val' ty'
         | _ => false
       | _, _ => false) = true →
      ∃ ty' val',
        v2PiLpiElab st lps val fuel [] tyE = some ty' ∧
        v2PiLpiElab st lps val fuel [] valE = some val' ∧
        TrExprS env lkenvC lps .empty tyE ty'.toVExpr ∧
        TrExprS env lkenvC lps .empty valE val'.toVExpr ∧
        ty'.toVExpr.WF lps.length 0 ∧ val'.toVExpr.WF lps.length 0 ∧
        ty'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
        val'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
        HasTypeB (fun k => k ≤ 8) budSub env lps.length val [] val'.toVExpr ty'.toVExpr := by
    intro lps tyE valE h
    cases hTy : v2PiLpiElab st lps val fuel [] tyE with
    | none => rw [hTy] at h; cases h
    | some ty' =>
      cases hVal : v2PiLpiElab st lps val fuel [] valE with
      | none => rw [hTy, hVal] at h; cases h
      | some val' =>
        rw [hTy, hVal] at h; dsimp only at h
        cases hIT : (v2PiLpiStep st lps.length val fuel).1 [] ty' with
        | none => rw [hIT] at h; cases h
        | some sT =>
          rw [hIT] at h; cases sT with
          | sort u =>
            simp only [Bool.and_eq_true] at h
            obtain ⟨hInf, _, hDef⟩ := lpi_step_sound hcl hSt lps.length val fuel
            obtain ⟨_, hwfT, hhcT⟩ := hInf [] ty' (.sort u) hIT
            obtain ⟨hHT, hwfV, hhcV⟩ := lpi_chkTy_sound hInf hDef h.2
            exact ⟨ty', val', rfl, rfl, lpi_elab_sound hcl hSt hTy,
              lpi_elab_sound hcl hSt hVal, hwfT, hwfV, hhcT, hhcV, hHT⟩
          | _ => cases h
  cases d with
  | defnDecl dv =>
    unfold v2PiLpiCheckDeclAt at hChk; dsimp only at hChk
    have ⟨hA, hBody⟩ := Bool.and_eq_true_iff.mp hChk
    have ⟨hSf, hNdB⟩ := Bool.and_eq_true_iff.mp hA
    obtain ⟨ty', val', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hClose dv.toConstantVal.levelParams dv.toConstantVal.type dv.value hBody
    exact Or.inl ⟨dv, ty', val', rfl, lpi_isSafeDef_eq hSf, lpi_namesNodup_nodup hNdB,
      h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | thmDecl tv =>
    unfold v2PiLpiCheckDeclAt at hChk; dsimp only at hChk
    have ⟨hNdB, hBody⟩ := Bool.and_eq_true_iff.mp hChk
    obtain ⟨ty', val', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hClose tv.toConstantVal.levelParams tv.toConstantVal.type tv.value hBody
    exact Or.inr ⟨tv, ty', val', rfl, lpi_namesNodup_nodup hNdB,
      h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | _ => cases hChk

theorem v2PiLpiCheckDecl_sound {st : V2PiLpiSymTab} {budSub : VBudget} {env : Spec.VEnv}
    {lkenvC : LkEnv} {d : LkDecl}
    (hcl : env.Closed) (hSt : v2PiLpiSymTabInv st budSub env lkenvC)
    (hChk : v2PiLpiCheckDecl st d = true) :
    (∃ dv ty' val' ok0B, d = .defnDecl dv ∧ dv.safety = .safeDef ∧
      dv.toConstantVal.levelParams.Nodup ∧
      v2PiLpiDeclEntries st d =
        [(lkNameToVName dv.toConstantVal.name, dv.toConstantVal.levelParams.length,
          ok0B, ty', some val')] ∧
      TrExprS env lkenvC dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty'.toVExpr ∧
      TrExprS env lkenvC dv.toConstantVal.levelParams .empty dv.value val'.toVExpr ∧
      ty'.toVExpr.WF dv.toConstantVal.levelParams.length 0 ∧
      val'.toVExpr.WF dv.toConstantVal.levelParams.length 0 ∧
      ty'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      val'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      HasTypeB (fun k => k ≤ 8) budSub env dv.toConstantVal.levelParams.length
        (v2PiVal dv.toConstantVal.levelParams.length) [] val'.toVExpr ty'.toVExpr ∧
      (ok0B = true →
        HasTypeB (fun k => k ≤ 8) budSub env dv.toConstantVal.levelParams.length v2PiVal0 []
          val'.toVExpr ty'.toVExpr)) ∨
    (∃ (tv : LkTheoremVal) (ty' val' : V2LitExpr) (ok0B : Bool), d = .thmDecl tv ∧
      tv.toConstantVal.levelParams.Nodup ∧
      v2PiLpiDeclEntries st d =
        [(lkNameToVName tv.toConstantVal.name, tv.toConstantVal.levelParams.length,
          ok0B, ty', none)] ∧
      TrExprS env lkenvC tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty'.toVExpr ∧
      TrExprS env lkenvC tv.toConstantVal.levelParams .empty tv.value val'.toVExpr ∧
      ty'.toVExpr.WF tv.toConstantVal.levelParams.length 0 ∧
      val'.toVExpr.WF tv.toConstantVal.levelParams.length 0 ∧
      ty'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      val'.toVExpr.hasConst (fun n => (env.constants n).isNone) = false ∧
      HasTypeB (fun k => k ≤ 8) budSub env tv.toConstantVal.levelParams.length
        (v2PiVal tv.toConstantVal.levelParams.length) [] val'.toVExpr ty'.toVExpr ∧
      (ok0B = true →
        HasTypeB (fun k => k ≤ 8) budSub env tv.toConstantVal.levelParams.length v2PiVal0 []
          val'.toVExpr ty'.toVExpr)) := by
  by_cases hLit : v2PiLitCheckDecl st.2 d = true
  · rcases v2PiLitCheckDecl_sound (lkenvC := lkenvC) hSt.1 hLit with
      ⟨dv, ty', val', rfl, hSf, hNd, hTyO, hValO, hTrT, hTrV, hWfT, hWfV, hHcT, hHcV, hHT1, hHT0⟩ |
      ⟨tv, ty', val', rfl, hNd, hTyO, _, hTrT, hTrV, hWfT, hWfV, hHcT, hHcV, hHT1, hHT0⟩
    · refine Or.inl ⟨dv, ty', val',
        dv.toConstantVal.levelParams.isEmpty ||
          v2PiLitCheckDeclAt st.2 true v2PiVal0 v2PiLitDefaultFuel (.defnDecl dv),
        rfl, hSf, hNd, ?_, hTrT, hTrV, hWfT, hWfV, hHcT, hHcV, hHT1, hHT0⟩
      simp [v2PiLpiDeclEntries, hLit, v2PiLitDeclEntries, hTyO, hValO]
    · refine Or.inr ⟨tv, ty', val',
        tv.toConstantVal.levelParams.isEmpty ||
          v2PiLitCheckDeclAt st.2 true v2PiVal0 v2PiLitDefaultFuel (.thmDecl tv),
        rfl, hNd, ?_, hTrT, hTrV, hWfT, hWfV, hHcT, hHcV, hHT1, hHT0⟩
      simp [v2PiLpiDeclEntries, hLit, v2PiLitDeclEntries, hTyO]
  · have hLitF : v2PiLitCheckDecl st.2 d = false := Bool.eq_false_iff.mpr hLit
    unfold v2PiLpiCheckDecl at hChk; rw [hLitF, Bool.false_or] at hChk
    cases hd : d with
    | defnDecl dv =>
      rw [hd] at hChk hLitF; dsimp only at hChk
      rcases v2PiLpiCheckDeclAt_sound hcl hSt hChk with
        ⟨dv', ty', val', hEq, hSf, hNd, hTyO, hValO, hTrT, hTrV, hWfT, hWfV, hHcT, hHcV, hHT1⟩ |
        ⟨_, _, _, hEq, _⟩
      · injection hEq with hEq; subst hEq
        refine Or.inl ⟨dv, ty', val',
          dv.toConstantVal.levelParams.isEmpty ||
            v2PiLpiCheckDeclAt st v2PiVal0 v2PiLpiDefaultFuel (.defnDecl dv),
          rfl, hSf, hNd, ?_, hTrT, hTrV, hWfT, hWfV, hHcT, hHcV, hHT1, fun h0 => ?_⟩
        · simp [v2PiLpiDeclEntries, hLitF, hTyO, hValO]
        · rcases Bool.or_eq_true_iff.mp h0 with hEmp | hChk0
          · cases hlps : dv.toConstantVal.levelParams with
            | cons _ _ => rw [hlps] at hEmp; cases hEmp
            | nil =>
              have hVEq : v2PiVal 0 = v2PiVal0 := by funext i; rfl
              simpa only [hlps, List.length_nil, hVEq] using hHT1
          · rcases v2PiLpiCheckDeclAt_sound hcl hSt hChk0 with
              ⟨dv2, ty2, val2, hEq2, _, _, hTyO2, hValO2, _, _, _, _, _, _, hHT0⟩ |
              ⟨_, _, _, hEq2, _⟩
            · injection hEq2 with hEq2; subst hEq2
              rw [lpi_elab_det hTyO2 hTyO, lpi_elab_det hValO2 hValO] at hHT0; exact hHT0
            · cases hEq2
      · cases hEq
    | thmDecl tv =>
      rw [hd] at hChk hLitF; dsimp only at hChk
      rcases v2PiLpiCheckDeclAt_sound hcl hSt hChk with
        ⟨_, _, _, hEq, _⟩ |
        ⟨tv', ty', val', hEq, hNd, hTyO, hValO, hTrT, hTrV, hWfT, hWfV, hHcT, hHcV, hHT1⟩
      · cases hEq
      · injection hEq with hEq; subst hEq
        refine Or.inr ⟨tv, ty', val',
          tv.toConstantVal.levelParams.isEmpty ||
            v2PiLpiCheckDeclAt st v2PiVal0 v2PiLpiDefaultFuel (.thmDecl tv),
          rfl, hNd, ?_, hTrT, hTrV, hWfT, hWfV, hHcT, hHcV, hHT1, fun h0 => ?_⟩
        · simp [v2PiLpiDeclEntries, hLitF, hTyO]
        · rcases Bool.or_eq_true_iff.mp h0 with hEmp | hChk0
          · cases hlps : tv.toConstantVal.levelParams with
            | cons _ _ => rw [hlps] at hEmp; cases hEmp
            | nil =>
              have hVEq : v2PiVal 0 = v2PiVal0 := by funext i; rfl
              simpa only [hlps, List.length_nil, hVEq] using hHT1
          · rcases v2PiLpiCheckDeclAt_sound hcl hSt hChk0 with
              ⟨_, _, _, hEq2, _⟩ |
              ⟨tv2, ty2, val2, hEq2, _, hTyO2, hValO2, _, _, _, _, _, _, hHT0⟩
            · cases hEq2
            · injection hEq2 with hEq2; subst hEq2
              rw [lpi_elab_det hTyO2 hTyO, lpi_elab_det hValO2 hValO] at hHT0; exact hHT0
    | axDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ | inductDecl _ _ _ _ =>
      rw [hd] at hChk; cases hChk

end

#assert_std3 v2PiLpiCheckDeclAt_sound
#assert_std3 v2PiLpiCheckDecl_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PostIndLpiTc
