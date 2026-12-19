/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuel
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Invariant-Carrying Existential-Fuel Relocation Lock-Step
(`SingleFile/UnivNativeBinSlabIndepAnyFuelInv`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
- `zsNoHdrI64Flat` / `zsFnNoHdrI64`: lightweight 20-line syntactic check guaranteeing that no
  checked `store i64` ever writes through a header pointer into read-only-pointer struct region
  `r_ro` (so pointer slots of `r_ro` remain immutable across checked callees!).
- `ZSCalleeSpecAnyInv`: invariant-carrying existential-fuel callee contract (`ZSMemRel ∧ Inv`),
  combining `zsRelocCheckFlat` + `zsFnNoHdrI64` for checked callees with semantic `ZSMemRel ∧ Inv`
  callees.
- `zsRelocCheckFlatAux_anyFuel_inv`, `ZSFnLockstepGoodAnyInv`, `zsFnRelocCheck_anyFuel_inv`, and
  `ZSFnLockstepGoodAnyInv.to_validPair_mid_ret`.
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepAnyFuelInv leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuelInv

open LeanQbe.T
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuel

public section

/-! ## 1. Lightweight `zsNoHdrI64Flat` Syntactic Check -/

/-- True iff `k` is a header/optHdr/shiftedBase kind targeting region `r`. -/
@[expose] def zsIsHdrOf (r : RegionId) : ZSRKind → Bool
  | .hdr r' _ _ _ | .optHdr r' _ | .shiftedBase r' _ => r' == r
  | _ => false

@[expose] def zsNoHdrI64Arg (nv : Nat) (isH : Trie Bool) {t : Ty} : Arg K t → Bool
  | .var idx => if idx < nv then isH.find? (nv - 1 - idx) == some true else false
  | .imm _ => false

@[expose] def zsNoHdrI64Args (nv : Nat) (isH : Trie Bool) :
    {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => false
  | _ :: _, (a, rest) => zsNoHdrI64Arg nv isH a || zsNoHdrI64Args nv isH rest

@[expose] def zsInsertBools (t : Trie Bool) (nv : Nat) : Nat → Bool → Trie Bool
  | 0, _ => t
  | n + 1, b => zsInsertBools (t.insert nv b) (nv + 1) n b

@[expose] def zsInsertBoolList (t : Trie Bool) (nv : Nat) : List Bool → Trie Bool
  | [] => t
  | b :: bs => zsInsertBoolList (t.insert nv b) (nv + 1) bs

mutual
@[expose] def zsNoHdrI64Flat (nv : Nat) (isH : Trie Bool) : {rs : List Ty} → TFlat rs → Bool
  | _, .let_ (ts := ts) op k =>
      zsNoHdrI64Flat (nv + ts.length)
        (zsInsertBools isH nv ts.length (zsNoHdrI64Args nv isH op.args)) k
  | _, .load _ _ k => zsNoHdrI64Flat (nv + 1) (isH.insert nv false) k
  | _, .store (t := t) _ a k =>
      (if t == i64 then !zsNoHdrI64Arg nv isH a else true) && zsNoHdrI64Flat nv isH k
  | _, .call _ bs _ k _ =>
      zsNoHdrI64Flat (nv + bs.length) (zsInsertBools isH nv bs.length false) k
  | _, .jnz _ t e => zsNoHdrI64Flat nv isH t && zsNoHdrI64Flat nv isH e
  | _, .jump _ args => !zsNoHdrI64Args nv isH args
  | _, .group bodies k => zsNoHdrI64Blocks nv isH bodies && zsNoHdrI64Flat nv isH k
  | _, .ret _ | _, .exit _ _ | _, .hlt => true
  | _, _ => false

@[expose] def zsNoHdrI64Blocks (nv : Nat) (isH : Trie Bool) :
    {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, [], .nil => true
  | _, ts :: _, .cons b bs =>
      zsNoHdrI64Flat (nv + ts.length) (zsInsertBools isH nv ts.length false) b &&
        zsNoHdrI64Blocks nv isH bs
end

@[expose] def zsFnNoHdrI64 (r_ro : RegionId) (sig : ZSSig) (fn : Fn) : Bool :=
  let bs := sig.argKinds.map (zsIsHdrOf r_ro)
  zsNoHdrI64Flat fn.as.length (zsInsertBoolList Trie.empty 0 bs) (reifyFunc fn.body)

end

/-! ## 2. Soundness of `zsNoHdrI64Flat` Paired with `zsRelocCheckFlatAux` -/

private def ZSEnvNoHdrOf (r_ro : RegionId) (nv : Nat) (env : Trie ZSVarInfo)
    (isH : Trie Bool) : Prop :=
  ∀ k < nv, isH.find? k ≠ some true → ∀ vi, env.find? k = some vi → zsIsHdrOf r_ro vi.kind = false

private theorem zsInsertBools_find? (t : Trie Bool) (nv n : Nat) (b : Bool) (k : Nat) :
    (zsInsertBools t nv n b).find? k =
      if nv ≤ k ∧ k < nv + n then some b else t.find? k := by
  induction n generalizing t nv with
  | zero =>
    simp only [zsInsertBools, show ¬ (nv ≤ k ∧ k < nv + 0) by omega, ↓reduceIte]
  | succ n ih =>
    dsimp only [zsInsertBools]
    rw [ih (t.insert nv b) (nv + 1)]
    by_cases h1 : nv + 1 ≤ k ∧ k < nv + 1 + n
    · simp only [h1, show nv ≤ k ∧ k < nv + (n + 1) by omega, and_self, ↓reduceIte]
    · simp only [h1, ↓reduceIte, Trie.find?_insert]
      by_cases heq : k = nv
      · subst k
        simp only [show nv ≤ nv ∧ nv < nv + (n + 1) by omega, and_self, ↓reduceIte]
      · simp only [heq, show ¬ (nv ≤ k ∧ k < nv + (n + 1)) by omega, ↓reduceIte]

private theorem zsInsertBoolList_find? (t : Trie Bool) (nv : Nat) (bs : List Bool) (k : Nat) :
    (zsInsertBoolList t nv bs).find? k =
      if h : nv ≤ k ∧ k < nv + bs.length then some (bs[k - nv]'(by omega)) else t.find? k := by
  induction bs generalizing t nv with
  | nil =>
    simp only [zsInsertBoolList, List.length_nil, show ¬ (nv ≤ k ∧
      k < nv + 0) by omega, ↓reduceDIte]
  | cons b bs ih =>
    dsimp only [zsInsertBoolList, List.length_cons]
    rw [ih (t.insert nv b) (nv + 1)]
    by_cases h1 : nv + 1 ≤ k ∧ k < nv + 1 + bs.length
    · simp only [h1, show nv ≤ k ∧ k < nv + (bs.length + 1) by omega, and_self, ↓reduceDIte]
      congr 1
      have hidx : k - nv = (k - (nv + 1)) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
    · simp only [h1, ↓reduceDIte, Trie.find?_insert]
      by_cases heq : k = nv
      · subst k
        simp only [show nv ≤ nv ∧ nv < nv + (bs.length + 1) by omega, and_self,
          ↓reduceIte, ↓reduceDIte, Nat.sub_self, List.getElem_cons_zero]
      · simp only [heq, show ¬ (nv ≤ k ∧ k < nv + (bs.length + 1)) by omega,
          ↓reduceIte, ↓reduceDIte]

private theorem zsInsertVarInfos_find? (env : Trie ZSVarInfo) (nv : Nat)
    (vis : List ZSVarInfo) (k : Nat) :
    (zsInsertVarInfos env nv vis).find? k =
      if h : nv ≤ k ∧ k < nv + vis.length then some (vis[k - nv]'(by omega)) else env.find? k := by
  induction vis generalizing env nv with
  | nil =>
    simp only [zsInsertVarInfos, List.length_nil, show ¬ (nv ≤ k ∧
      k < nv + 0) by omega, ↓reduceDIte]
  | cons vi vis ih =>
    dsimp only [zsInsertVarInfos, List.length_cons]
    rw [ih (env.insert nv vi) (nv + 1)]
    by_cases h1 : nv + 1 ≤ k ∧ k < nv + 1 + vis.length
    · simp only [h1, show nv ≤ k ∧ k < nv + (vis.length + 1) by omega, and_self, ↓reduceDIte]
      congr 1
      have hidx : k - nv = (k - (nv + 1)) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
    · simp only [h1, ↓reduceDIte, Trie.find?_insert]
      by_cases heq : k = nv
      · subst k
        simp only [show nv ≤ nv ∧ nv < nv + (vis.length + 1) by omega, and_self,
          ↓reduceIte, ↓reduceDIte, Nat.sub_self, List.getElem_cons_zero]
      · simp only [heq, show ¬ (nv ≤ k ∧ k < nv + (vis.length + 1)) by omega,
          ↓reduceIte, ↓reduceDIte]

private theorem zsInsertRKinds_find? (env : Trie ZSVarInfo) (nv : Nat)
    (ks : List ZSRKind) (k : Nat) :
    (zsInsertRKinds env nv ks).find? k =
      if h : nv ≤ k ∧ k < nv + ks.length then some (.ofKind (ks[k - nv]'(by omega)))
      else env.find? k := by
  induction ks generalizing env nv with
  | nil =>
    simp only [zsInsertRKinds, List.length_nil, show ¬ (nv ≤ k ∧ k < nv + 0) by omega, ↓reduceDIte]
  | cons kk ks ih =>
    dsimp only [zsInsertRKinds, List.length_cons]
    rw [ih (env.insert nv (.ofKind kk)) (nv + 1)]
    by_cases h1 : nv + 1 ≤ k ∧ k < nv + 1 + ks.length
    · simp only [h1, show nv ≤ k ∧ k < nv + (ks.length + 1) by omega, and_self, ↓reduceDIte]
      congr 1
      have hidx : k - nv = (k - (nv + 1)) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ]
    · simp only [h1, ↓reduceDIte, Trie.find?_insert]
      by_cases heq : k = nv
      · subst k
        simp only [show nv ≤ nv ∧ nv < nv + (ks.length + 1) by omega, and_self,
          ↓reduceIte, ↓reduceDIte, Nat.sub_self, List.getElem_cons_zero]
      · simp only [heq, show ¬ (nv ≤ k ∧ k < nv + (ks.length + 1)) by omega,
          ↓reduceIte, ↓reduceDIte]

private theorem zsEnvNoHdrOf_init (r_ro : RegionId) (ks : List ZSRKind) :
    ZSEnvNoHdrOf r_ro ks.length (zsInsertRKinds Trie.empty 0 ks)
      (zsInsertBoolList Trie.empty 0 (ks.map (zsIsHdrOf r_ro))) := by
  intro k hk hnot vi hfd
  rw [zsInsertBoolList_find?] at hnot
  rw [zsInsertRKinds_find?] at hfd
  simp only [Nat.zero_le, true_and, Nat.zero_add, List.length_map, hk, ↓reduceDIte, Nat.sub_zero,
    List.getElem_map, Option.some.injEq] at hnot hfd
  subst hfd; cases hb : zsIsHdrOf r_ro (ks[k]'hk)
  · exact hb
  · exact False.elim (hnot (congrArg some hb))

private theorem zsEnvNoHdrOf_pushFalse {r_ro : RegionId} {nv : Nat} {env : Trie ZSVarInfo}
    {isH : Trie Bool} (h : ZSEnvNoHdrOf r_ro nv env isH) {ks : List ZSRKind}
    (hks : ∀ k ∈ ks, zsIsHdrOf r_ro k = false) :
    ZSEnvNoHdrOf r_ro (nv + ks.length) (zsInsertRKinds env nv ks)
      (zsInsertBools isH nv ks.length false) := by
  intro k hk hnot vi hfd
  rw [zsInsertBools_find?] at hnot
  rw [zsInsertRKinds_find?] at hfd
  by_cases hge : nv ≤ k
  · simp only [hge, hk, and_self, ↓reduceDIte, Option.some.injEq] at hfd
    subst hfd; exact hks _ (List.getElem_mem _)
  · simp only [hge, false_and, ↓reduceIte, ↓reduceDIte] at hnot hfd
    exact h k (by omega) hnot vi hfd

private theorem zsArgInfo_noHdrOf {r_ro : RegionId} {nv : Nat} {env : Trie ZSVarInfo}
    {isH : Trie Bool} (h : ZSEnvNoHdrOf r_ro nv env isH) {t : Ty} {a : Arg K t} {vi : ZSVarInfo}
    (hai : zsArgInfo nv env t a = some vi) (hno : zsNoHdrI64Arg nv isH a = false) :
    zsIsHdrOf r_ro vi.kind = false := by
  cases a with
  | var idx =>
    dsimp only [zsArgInfo] at hai; dsimp only [zsNoHdrI64Arg] at hno
    by_cases hlt : idx < nv
    · simp only [hlt, ↓reduceIte] at hai
      simp only [hlt, ↓reduceIte, beq_eq_false_iff_ne] at hno
      have hpos : 0 < nv := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Nat.not_lt_zero _ hlt
      exact h (nv - 1 - idx) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpos Nat.zero_lt_one))
        hno vi hai
    · simp only [hlt, ↓reduceIte] at hai; cases hai
  | imm c =>
    dsimp only [zsArgInfo] at hai
    cases t <;> cases hai <;> rfl

private theorem zsJoin_noHdrOf {r_ro : RegionId} {ka kb kc : ZSRKind}
    (ha : zsIsHdrOf r_ro ka = false) (hb : zsIsHdrOf r_ro kb = false)
    (hj : ka.join kb = some kc) : zsIsHdrOf r_ro kc = false := by
  have h00 : ∀ {r : RegionId} {lo hi : Nat}, (r == r_ro) = false →
      (if (lo == hi) = true then some (ZSRKind.optHdr r lo) else some (ZSRKind.optPtr r)) =
        some kc → zsIsHdrOf r_ro kc = false := by
    intro r lo hi hr h
    split at h
    · cases h; exact hr
    · cases h; rfl
  cases ka with
  | scal sa =>
    cases sa with
    | range a b _ =>
      cases a <;> cases b <;> cases kb <;> simp only [ZSRKind.join] at hj
      case zero.zero.ptr _ bnd => cases bnd <;> cases hj <;> rfl
      case zero.zero.hdr _ _ _ _ => exact h00 hb hj
      case zero.zero.optHdr _ _ => cases hj; exact hb
      case zero.succ.ptr _ bnd | succ.zero.ptr _ bnd | succ.succ.ptr _ bnd =>
        cases bnd <;> cases hj <;> rfl
      all_goals cases hj <;> rfl
    | _ =>
      cases kb with
      | ptr _ bnd => cases bnd <;> simp only [ZSRKind.join] at hj <;> cases hj <;> rfl
      | _ => simp only [ZSRKind.join] at hj; cases hj <;> rfl
  | ptr r₁ b₁ =>
    cases kb with
    | scal sb =>
      cases sb with
      | range a b _ =>
        cases a <;> cases b <;> cases b₁ <;> simp only [ZSRKind.join] at hj <;> cases hj <;> rfl
      | _ => cases b₁ <;> simp only [ZSRKind.join] at hj <;> cases hj <;> rfl
    | ptr _ _ | hdr _ _ _ _ | optPtrOff _ =>
      simp only [ZSRKind.join] at hj; split at hj <;> cases hj; rfl
    | optPtr _ =>
      cases b₁ <;> simp only [ZSRKind.join] at hj
      all_goals first | cases hj | (split at hj <;> cases hj; rfl)
    | optHdr _ _ | shiftedBase _ _ | wrapLimit _ =>
      cases b₁ <;> simp only [ZSRKind.join] at hj <;> cases hj
  | hdr r₁ lo₁ hi₁ s₁ =>
    cases kb with
    | scal sb =>
      cases sb with
      | range a b _ =>
        cases a <;> cases b <;> simp only [ZSRKind.join] at hj
        · exact h00 ha hj
        all_goals cases hj
      | _ => simp only [ZSRKind.join] at hj; cases hj
    | hdr _ _ _ _ =>
      simp only [ZSRKind.join] at hj; split at hj <;> cases hj; exact ha
    | optHdr _ _ =>
      simp only [ZSRKind.join] at hj; split at hj <;> cases hj; exact hb
    | ptr _ _ | optPtr _ | optPtrOff _ =>
      simp only [ZSRKind.join] at hj; split at hj <;> cases hj; rfl
    | shiftedBase _ _ | wrapLimit _ => simp only [ZSRKind.join] at hj; cases hj
  | optPtr r₁ =>
    cases kb with
    | scal sb =>
      cases sb with
      | range a b _ =>
        cases a <;> cases b <;> simp only [ZSRKind.join] at hj <;> cases hj <;> rfl
      | _ => simp only [ZSRKind.join] at hj; cases hj
    | ptr _ b₂ =>
      cases b₂ <;> simp only [ZSRKind.join] at hj
      all_goals first | cases hj | (split at hj <;> cases hj; rfl)
    | hdr _ _ _ _ | optPtr _ | optPtrOff _ =>
      simp only [ZSRKind.join] at hj; split at hj <;> cases hj; rfl
    | optHdr _ _ | shiftedBase _ _ | wrapLimit _ => simp only [ZSRKind.join] at hj; cases hj
  | optHdr r₁ o₁ =>
    cases kb with
    | scal sb =>
      cases sb with
      | range a b _ =>
        cases a <;> cases b <;> simp only [ZSRKind.join] at hj
        · cases hj; exact ha
        all_goals cases hj
      | _ => simp only [ZSRKind.join] at hj; cases hj
    | optHdr _ _ | hdr _ _ _ _ =>
      simp only [ZSRKind.join] at hj; split at hj <;> cases hj; exact ha
    | optPtrOff _ =>
      simp only [ZSRKind.join] at hj; split at hj <;> cases hj; rfl
    | ptr _ _ | optPtr _ | shiftedBase _ _ | wrapLimit _ => simp only [ZSRKind.join] at hj; cases hj
  | optPtrOff r₁ =>
    cases kb with
    | scal _ => simp only [ZSRKind.join] at hj; cases hj; rfl
    | ptr _ _ | hdr _ _ _ _ | optPtr _ | optHdr _ _ | optPtrOff _ =>
      simp only [ZSRKind.join] at hj; split at hj <;> cases hj; rfl
    | shiftedBase _ _ | wrapLimit _ => simp only [ZSRKind.join] at hj; cases hj
  | shiftedBase r₁ h₁ =>
    cases kb with
    | shiftedBase _ _ =>
      simp only [ZSRKind.join] at hj; split at hj <;> cases hj; exact ha
    | _ => simp only [ZSRKind.join] at hj; cases hj
  | wrapLimit r₁ =>
    cases kb with
    | wrapLimit _ =>
      simp only [ZSRKind.join] at hj; split at hj <;> cases hj; rfl
    | _ => simp only [ZSRKind.join] at hj; cases hj

private theorem zsCheckAddPtrScal_noHdrOf {cfg : ZSCfg} {r_ro : RegionId} {ka kb kc : ZSRKind}
    (ha : zsIsHdrOf r_ro ka = false) (h : zsCheckAddPtrScal cfg ka kb = some kc) :
    zsIsHdrOf r_ro kc = false := by
  cases ka <;> cases kb
  case hdr.scal r lo hi step sb =>
    cases sb with
    | range a b s =>
      simp only [zsCheckAddPtrScal] at h
      split at h
      · split at h
        · cases h; exact ha
        · split at h <;> (cases h; rfl)
      · cases h
    | regCap r' lo' =>
      cases lo <;> cases hi <;> cases step <;>
        (simp only [zsCheckAddPtrScal] at h; split at h <;> cases h; rfl)
    | _ => simp only [zsCheckAddPtrScal] at h; split at h <;> cases h; rfl
  case ptr.scal r bnd sb =>
    cases bnd <;> cases sb <;> simp only [zsCheckAddPtrScal] at h
    all_goals
      split at h
      · first
        | (cases h; rfl)
        | (split at h
           · cases h; rfl
           · first | (cases h; rfl) | (split at h <;> (cases h; rfl)))
      · cases h
  case shiftedBase.scal r hh sb =>
    cases sb with
    | range a b _ =>
      simp only [zsCheckAddPtrScal] at h
      split at h
      · split at h
        · cases h; exact ha
        · cases h; rfl
      · cases h
    | shiftedCap r' h' lo =>
      simp only [zsCheckAddPtrScal] at h
      split at h
      · split at h <;> (cases h; rfl)
      · cases h
    | _ => simp only [zsCheckAddPtrScal] at h; split at h <;> cases h; rfl
  case optPtr.scal | optHdr.scal | optPtrOff.scal =>
    simp only [zsCheckAddPtrScal] at h; split at h <;> cases h; rfl
  all_goals simp only [zsCheckAddPtrScal] at h; cases h

private theorem zsCheckAndPtrMask_noHdrOf {cfg : ZSCfg} {r_ro : RegionId} {kp kc : ZSRKind}
    {m : Nat} (hp : zsIsHdrOf r_ro kp = false) (h : zsCheckAndPtrMask cfg kp m = some kc) :
    zsIsHdrOf r_ro kc = false := by
  cases kp <;> simp only [zsCheckAndPtrMask] at h
  case hdr r lo hi step =>
    split at h
    · split at h
      · split at h <;> (cases h; rfl)
      · split at h
        · split at h <;> (cases h; exact hp)
        · cases h
    · cases h
  case ptr r bnd =>
    split at h
    · split at h
      · cases h; rfl
      · split at h
        · cases bnd <;> cases h <;> rfl
        · cases h
    · cases h
  all_goals cases h

private theorem zsCheckOpSub_noHdrOf {cfg : ZSCfg} {r_ro : RegionId} {n : Nat}
    {la lb : Option Nat} {va vb : ZSVarInfo} {vis : List ZSVarInfo}
    (ha : zsIsHdrOf r_ro va.kind = false)
    (h : zsCheckOpSub cfg n la lb va vb = some vis) :
    ∀ vi ∈ vis, zsIsHdrOf r_ro vi.kind = false := by
  have hret_scal : ∀ (k : ZSRKind), zsIsHdrOf r_ro k = false →
      ∀ (tr fr : List ZSBranchRef) (kb : Option Bool) (lp : List Nat) (df : Option (RegionId ×
        Nat)),
      ∀ vi ∈ ([⟨k, tr, fr, kb, lp, df⟩] : List ZSVarInfo), zsIsHdrOf r_ro vi.kind = false := by
    intro k hk _ _ _ _ _ vi hvi; simp only [List.mem_singleton] at hvi; subst hvi; exact hk
  cases hka : va.kind <;> cases hkb : vb.kind
  case scal.scal =>
    simp only [zsCheckOpSub, hka, hkb] at h; cases h; exact hret_scal _ rfl _ _ _ _ _
  case scal.hdr sa r lo hi step =>
    cases sa with
    | range _ _ _ =>
      cases lo <;> cases hi <;> cases step <;> simp only [zsCheckOpSub, hka, hkb] at h
      · split at h
        · cases h; exact hret_scal _ rfl _ _ _ _ _
        · cases h
      all_goals
        split at h
        · cases h
        · dsimp only [zsPtrRegion?] at h; cases h
    | _ =>
      simp only [zsCheckOpSub, hka, hkb] at h
      split at h
      · cases h
      · dsimp only [zsPtrRegion?] at h; cases h
  case hdr.scal r lo hi step sb =>
    cases sb with
    | range a b _ =>
      simp only [zsCheckOpSub, hka, hkb] at h
      split at h
      · split at h
        · cases h; exact hret_scal _ (by simpa [zsIsHdrOf, hka] using ha) _ _ _ _ _
        · cases h; exact hret_scal _ rfl _ _ _ _ _
      · cases h
    | _ =>
      simp only [zsCheckOpSub, hka, hkb] at h
      split at h
      · cases h; exact hret_scal _ rfl _ _ _ _ _
      · cases h
  case ptr.scal r bnd sb =>
    cases bnd <;> cases sb <;> simp only [zsCheckOpSub, hka, hkb] at h
    all_goals
      split at h
      · first
        | (cases h; exact hret_scal _ rfl _ _ _ _ _)
        | (split at h <;> (cases h; exact hret_scal _ rfl _ _ _ _ _))
      · cases h
  case optPtr.scal | optHdr.scal | optPtrOff.scal =>
    simp only [zsCheckOpSub, hka, hkb] at h
    split at h
    · cases h; exact hret_scal _ rfl _ _ _ _ _
    · cases h
  all_goals
    simp only [zsCheckOpSub, hka, hkb] at h
    split at h
    · cases h
    · dsimp only [zsPtrRegion?] at h
      first
      | cases h
      | (split at h <;> cases h; exact hret_scal _ rfl _ _ _ _ _)

private theorem zsCheckOpAdd_noHdrOf {cfg : ZSCfg} {r_ro : RegionId} {n : Nat}
    {va vb : ZSVarInfo} {vis : List ZSVarInfo}
    (ha : zsIsHdrOf r_ro va.kind = false) (hb : zsIsHdrOf r_ro vb.kind = false)
    (h : zsCheckOpAdd cfg n va vb = some vis) :
    ∀ vi ∈ vis, zsIsHdrOf r_ro vi.kind = false := by
  unfold zsCheckOpAdd at h
  cases hka : va.kind <;> cases hkb : vb.kind <;> rw [hka, hkb] at h <;> dsimp only at h
  · cases h; intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi; rfl
  all_goals
    split at h
    · cases h
    · cases h1 : zsCheckAddPtrScal cfg _ _ with
      | some kc =>
        rw [h1] at h; cases h; intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi
        exact zsCheckAddPtrScal_noHdrOf (hka ▸ ha) h1
      | none =>
        rw [h1] at h
        cases h2 : zsCheckAddPtrScal cfg _ _ with
        | none => rw [h2] at h; cases h
        | some kc =>
          rw [h2] at h; cases h; intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi
          exact zsCheckAddPtrScal_noHdrOf (hkb ▸ hb) h2

private theorem zsCheckOpAnd_noHdrOf {cfg : ZSCfg} {r_ro : RegionId} {n : Nat}
    {va vb : ZSVarInfo} {vis : List ZSVarInfo}
    (ha : zsIsHdrOf r_ro va.kind = false) (hb : zsIsHdrOf r_ro vb.kind = false)
    (h : zsCheckOpAnd cfg n va vb = some vis) :
    ∀ vi ∈ vis, zsIsHdrOf r_ro vi.kind = false := by
  have hmask : ∀ {kp : ZSRKind} {m m' : Nat}, zsIsHdrOf r_ro kp = false →
      (if (n == 64 && m == m') = true then
        (zsCheckAndPtrMask cfg kp m).map fun k => [ZSVarInfo.ofKind k] else none) = some vis →
      ∀ vi ∈ vis, zsIsHdrOf r_ro vi.kind = false := by
    intro kp m m' hkp hcond
    split at hcond
    · cases hm : zsCheckAndPtrMask cfg kp m with
      | none => rw [hm] at hcond; cases hcond
      | some kc =>
        rw [hm] at hcond; cases hcond; intro vi hvi
        simp only [List.mem_singleton] at hvi; subst hvi
        exact zsCheckAndPtrMask_noHdrOf hkp hm
    · cases hcond
  cases hka : va.kind with
  | scal sa =>
    cases hkb : vb.kind with
    | scal sb =>
      simp only [zsCheckOpAnd, hka, hkb] at h
      cases h; intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi; rfl
    | _ =>
      simp only [zsCheckOpAnd, hka, hkb] at h
      cases sa with
      | range m m' _ => exact hmask (hkb ▸ hb) h
      | _ => cases h
  | _ =>
    cases hkb : vb.kind with
    | scal sb =>
      simp only [zsCheckOpAnd, hka, hkb] at h
      cases sb with
      | range m m' _ => exact hmask (hka ▸ ha) h
      | _ => cases h
    | _ => simp only [zsCheckOpAnd, hka, hkb] at h; cases h

private theorem zsCheckCmpBitsEqNe_noHdr {cfg : ZSCfg} {r_ro : RegionId} {o : CmpOp}
    {la lb : Option Nat} {ka kb : ZSRKind} {vc : ZSVarInfo}
    (h : zsCheckCmpBitsEqNe cfg o la lb ka kb = some vc) :
    zsIsHdrOf r_ro vc.kind = false := by
  have hdone : ∀ {b : Bool} {k : ZSRKind}, k = .scal .any →
      ∀ {t1 f1 t2 f2 : List ZSBranchRef} {kb1 kb2 : Option Bool} {lp1 lp2 : List Nat}
        {df1 df2 : Option (RegionId × Nat)},
      (if b = true then (⟨k, t1, f1, kb1, lp1, df1⟩ : ZSVarInfo) else ⟨k, t2, f2, kb2, lp2, df2⟩) =
        vc → zsIsHdrOf r_ro vc.kind = false := by
    intro b k hk _ _ _ _ _ _ _ _ _ _ heq; subst heq; subst hk; split <;> rfl
  cases ka with
  | scal sa =>
    cases sa with
    | range a b _ =>
      cases kb with
      | scal sb =>
        cases sb with
        | range c d _ =>
          cases a <;> cases b <;> cases c <;> cases d <;>
            simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at h <;> cases h
        | _ =>
          cases a <;> cases b <;>
            simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at h <;> cases h
      | ptr _ bnd =>
        cases a <;> cases b <;> cases bnd <;>
          simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at h
        all_goals first | cases h | (split at h <;> cases h; rfl)
      | optPtr _ | optHdr _ _ =>
        cases a <;> cases b <;> simp only [zsCheckCmpBitsEqNe] at h
        · split at h <;> cases h; exact hdone rfl rfl
        all_goals cases h
      | hdr _ _ _ _ | shiftedBase _ _ =>
        cases a <;> cases b <;>
          simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at h
        · split at h <;> cases h; rfl
        all_goals cases h
      | optPtrOff _ | wrapLimit _ =>
        cases a <;> cases b <;>
          simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at h <;> cases h
    | _ =>
      cases kb with
      | scal sb =>
        cases sb with
        | range c d _ =>
          cases c <;> cases d <;>
            simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at h <;> cases h
        | _ => simp only [zsCheckCmpBitsEqNe] at h; cases h
      | _ => simp only [zsCheckCmpBitsEqNe] at h; cases h
  | ptr r₁ b₁ =>
    cases kb with
    | scal sb =>
      cases sb with
      | range a b _ =>
        cases a <;> cases b <;> cases b₁ <;>
          simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at h
        all_goals first | cases h | (split at h <;> cases h; rfl)
      | _ => simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at h; cases h
    | optPtr _ | optHdr _ _ =>
      cases b₁ <;> simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?] at h
      all_goals first | cases h | (split at h <;> cases h; rfl)
    | _ =>
      simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at h
      first | cases h | (split at h <;> cases h; rfl)
  | optPtr _ | optHdr _ _ =>
    cases kb with
    | scal sb =>
      cases sb with
      | range a b _ =>
        cases a <;> cases b <;> simp only [zsCheckCmpBitsEqNe] at h
        · split at h <;> cases h; exact hdone rfl rfl
        all_goals cases h
      | _ => simp only [zsCheckCmpBitsEqNe] at h; cases h
    | ptr _ b₂ =>
      cases b₂ <;> simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?] at h
      all_goals first | cases h | (split at h <;> cases h; rfl)
    | _ =>
      simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?] at h
      first | cases h | (split at h <;> cases h; rfl)
  | _ =>
    cases kb with
    | scal sb =>
      cases sb with
      | range a b _ =>
        cases a <;> cases b <;>
          simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at h
        all_goals first | cases h | (split at h <;> cases h; rfl)
      | _ => simp only [zsCheckCmpBitsEqNe, zsPtrRegion?] at h; cases h
    | _ =>
      simp only [zsCheckCmpBitsEqNe, zsBoundedPtrRegion?, zsPtrRegion?] at h
      first | cases h | (split at h <;> cases h; rfl)

private theorem zsCheckCmpBits_noHdr {cfg : ZSCfg} {r_ro : RegionId} {n : Nat} {o : CmpOp}
    {la lb : Option Nat} {va vb vc : ZSVarInfo}
    (h : zsCheckCmpBits cfg n o la lb va vb = some vc) :
    zsIsHdrOf r_ro vc.kind = false := by
  cases hka : va.kind <;> cases hkb : vb.kind <;> simp only [zsCheckCmpBits, hka, hkb] at h
  case scal.scal => cases h; rfl
  all_goals
    split at h
    · cases h
    · cases hw : zsWrapCmpBool cfg o _ _ with
      | some _ => rw [hw] at h; cases h; rfl
      | none =>
        rw [hw] at h; dsimp only at h
        cases o <;> dsimp only at h
        · exact zsCheckCmpBitsEqNe_noHdr h
        · exact zsCheckCmpBitsEqNe_noHdr h
        case ult | ule | ugt | uge =>
          cases h1 : zsBoundedPtrRegion? _ with
          | none => rw [h1] at h; cases h
          | some r1 =>
            rw [h1] at h
            cases h2 : zsBoundedPtrRegion? _ with
            | none => rw [h2] at h; cases h
            | some r2 =>
              rw [h2] at h; dsimp only at h; split at h <;> cases h; rfl
        all_goals cases h

private theorem zsCheckOp_noHdrOf {cfg : ZSCfg} {r_ro : RegionId} {nv : Nat}
    {env : Trie ZSVarInfo} {isH : Trie Bool} (h : ZSEnvNoHdrOf r_ro nv env isH)
    {ts : List Ty} (op : Op K ts) {vis : List ZSVarInfo}
    (hcop : zsCheckOp cfg nv env op = some vis) (hno : zsNoHdrI64Args nv isH op.args = false) :
    ∀ vi ∈ vis, zsIsHdrOf r_ro vi.kind = false := by
  dsimp only [zsCheckOp] at hcop
  split at hcop
  · cases hcop
  rcases op with ⟨code, args⟩
  dsimp only at hcop hno
  cases code with
  | copy t | declassify t =>
    rcases args with ⟨a, ⟨⟩⟩
    simp only [zsNoHdrI64Args, Bool.or_false] at hno
    dsimp only [zsCheckOpCode] at hcop
    cases ha : zsArgInfo nv env t a with
    | none => rw [ha] at hcop; cases hcop
    | some va =>
      rw [ha] at hcop; cases hcop
      intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi
      exact zsArgInfo_noHdrOf h ha hno
  | select t =>
    rcases args with ⟨c, a, b, ⟨⟩⟩
    simp only [zsNoHdrI64Args, Bool.or_false, Bool.or_eq_false_iff] at hno
    dsimp only [zsCheckOpCode] at hcop
    cases hc : zsArgInfo nv env .bool c with
    | none => rw [hc] at hcop; cases hcop
    | some vc =>
      rw [hc] at hcop
      cases ha : zsArgInfo nv env t a with
      | none => rw [ha] at hcop; cases hcop
      | some va =>
        rw [ha] at hcop
        cases hb : zsArgInfo nv env t b with
        | none => rw [hb] at hcop; cases hcop
        | some vb =>
          rw [hb] at hcop; dsimp only at hcop
          split at hcop
          · cases hj : va.kind.join vb.kind with
            | none => rw [hj] at hcop; cases hcop
            | some kc =>
              rw [hj] at hcop; cases hcop
              intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi
              exact zsJoin_noHdrOf (zsArgInfo_noHdrOf h ha hno.2.1)
                (zsArgInfo_noHdrOf h hb hno.2.2) hj
          · cases hcop
  | add t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      simp only [zsNoHdrI64Args, Bool.or_false, Bool.or_eq_false_iff] at hno
      dsimp only [zsCheckOpCode] at hcop
      cases ha : zsArgInfo nv env (.bits n) a with
      | none => rw [ha] at hcop; cases hcop
      | some va =>
        rw [ha] at hcop
        cases hb : zsArgInfo nv env (.bits n) b with
        | none => rw [hb] at hcop; cases hcop
        | some vb =>
          rw [hb] at hcop
          exact zsCheckOpAdd_noHdrOf (zsArgInfo_noHdrOf h ha hno.1)
            (zsArgInfo_noHdrOf h hb hno.2) hcop
    | _ =>
      dsimp only [zsCheckOpCode] at hcop; split at hcop <;> cases hcop
      intro vi hvi; simp only [List.mem_map] at hvi; rcases hvi with ⟨_, _, rfl⟩; rfl
  | sub t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      simp only [zsNoHdrI64Args, Bool.or_false, Bool.or_eq_false_iff] at hno
      dsimp only [zsCheckOpCode] at hcop
      cases ha : zsArgInfo nv env (.bits n) a with
      | none => rw [ha] at hcop; cases hcop
      | some va =>
        rw [ha] at hcop
        cases hb : zsArgInfo nv env (.bits n) b with
        | none => rw [hb] at hcop; cases hcop
        | some vb =>
          rw [hb] at hcop
          exact zsCheckOpSub_noHdrOf (zsArgInfo_noHdrOf h ha hno.1) hcop
    | _ =>
      dsimp only [zsCheckOpCode] at hcop; split at hcop <;> cases hcop
      intro vi hvi; simp only [List.mem_map] at hvi; rcases hvi with ⟨_, _, rfl⟩; rfl
  | and t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      simp only [zsNoHdrI64Args, Bool.or_false, Bool.or_eq_false_iff] at hno
      dsimp only [zsCheckOpCode] at hcop
      cases ha : zsArgInfo nv env (.bits n) a with
      | none => rw [ha] at hcop; cases hcop
      | some va =>
        rw [ha] at hcop
        cases hb : zsArgInfo nv env (.bits n) b with
        | none => rw [hb] at hcop; cases hcop
        | some vb =>
          rw [hb] at hcop
          exact zsCheckOpAnd_noHdrOf (zsArgInfo_noHdrOf h ha hno.1)
            (zsArgInfo_noHdrOf h hb hno.2) hcop
    | _ =>
      dsimp only [zsCheckOpCode] at hcop; split at hcop <;> cases hcop
      intro vi hvi; simp only [List.mem_map] at hvi; rcases hvi with ⟨_, _, rfl⟩; rfl
  | prefetch _ =>
    rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hcop
    cases ha : zsArgInfo nv env i64 a <;> rw [ha] at hcop <;> cases hcop
    intro _ hvi; cases hvi
  | not t =>
    cases t with
    | bool =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hcop
      cases ha : zsArgInfo nv env .bool a with
      | none => rw [ha] at hcop; cases hcop
      | some va =>
        rw [ha] at hcop; dsimp only at hcop
        split at hcop <;> cases hcop
        intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi; rfl
    | bits n =>
      rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hcop
      cases ha : zsArgInfo nv env (.bits n) a with
      | none => rw [ha] at hcop; cases hcop
      | some va =>
        rw [ha] at hcop; cases va with
        | mk k _ _ _ _ _ =>
          cases k with
          | scal s =>
            cases s <;> dsimp only at hcop
            · cases hcop; intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi; rfl
            · split at hcop <;>
                (cases hcop; intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi; rfl)
            all_goals
              (cases hcop; intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi; rfl)
          | _ => cases hcop
    | _ =>
      dsimp only [zsCheckOpCode] at hcop; split at hcop <;> cases hcop
      intro vi hvi; simp only [List.mem_map] at hvi; rcases hvi with ⟨_, _, rfl⟩; rfl
  | zext m n | sext m n | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hcop
    split at hcop
    · cases ha : zsArgInfo nv env (.bits m) a with
      | none => rw [ha] at hcop; cases hcop
      | some va =>
        rw [ha] at hcop; cases va with
        | mk k _ _ _ _ _ =>
          cases k with
          | scal s =>
            cases s <;> dsimp only at hcop
            all_goals
              try (cases hcop; intro vi hvi; rw [List.mem_singleton] at hvi; subst hvi; rfl)
              try (split at hcop <;>
                (try
                  (cases hcop; intro vi hvi; rw [List.mem_singleton] at hvi; subst hvi; rfl)) <;>
                split at hcop <;>
                  (cases hcop; intro vi hvi; rw [List.mem_singleton] at hvi; subst hvi; rfl))
          | _ => cases hcop
    · cases hcop
  | ofBool n =>
    rcases args with ⟨a, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hcop
    cases ha : zsArgInfo nv env .bool a with
    | none => rw [ha] at hcop; cases hcop
    | some va =>
      rw [ha] at hcop; dsimp only at hcop
      split at hcop <;> cases hcop
      intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi; rfl
  | shl t | lshr t | mul t | xor t =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hcop
      cases ha : zsArgInfo nv env (.bits n) a with
      | none => rw [ha] at hcop; cases hcop
      | some va =>
        rw [ha] at hcop
        cases hb : zsArgInfo nv env (.bits n) b with
        | none => rw [hb] at hcop; cases hcop
        | some vb =>
          rw [hb] at hcop
          dsimp only [zsCheckOpShl, zsCheckOpLshr, zsCheckOpMul, zsCheckOpXor] at hcop
          cases hka : va.kind <;> cases hkb : vb.kind <;> rw [hka, hkb] at hcop <;> cases hcop
          intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi; rfl
    | _ =>
      dsimp only [zsCheckOpCode] at hcop; split at hcop <;> cases hcop
      intro vi hvi; simp only [List.mem_map] at hvi; rcases hvi with ⟨_, _, rfl⟩; rfl
  | cmp o t _ _ =>
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hcop
      cases ha : zsArgInfo nv env (.bits n) a with
      | none => rw [ha] at hcop; cases hcop
      | some va =>
        rw [ha] at hcop
        cases hb : zsArgInfo nv env (.bits n) b with
        | none => rw [hb] at hcop; cases hcop
        | some vb =>
          rw [hb] at hcop; dsimp only at hcop
          cases hcb : zsCheckCmpBits cfg n o (zsArgLevel? nv a) (zsArgLevel? nv b) va vb with
          | none => rw [hcb] at hcop; cases hcop
          | some vc =>
            rw [hcb] at hcop; cases hcop
            intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi
            exact zsCheckCmpBits_noHdr hcb
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩; dsimp only [zsCheckOpCode] at hcop
      cases ha : zsArgInfo nv env .bool a with
      | none => rw [ha] at hcop; cases hcop
      | some va =>
        rw [ha] at hcop
        cases hb : zsArgInfo nv env .bool b with
        | none => rw [hb] at hcop; cases hcop
        | some vb =>
          rw [hb] at hcop; dsimp only at hcop
          split at hcop <;> cases hcop
          intro vi hvi; simp only [List.mem_singleton] at hvi; subst hvi; rfl
    | _ =>
      dsimp only [zsCheckOpCode] at hcop; split at hcop <;> cases hcop
      intro vi hvi; simp only [List.mem_map] at hvi; rcases hvi with ⟨_, _, rfl⟩; rfl
  | _ =>
    dsimp only [zsCheckOpCode] at hcop; split at hcop <;> cases hcop
    intro vi hvi; simp only [List.mem_map] at hvi; rcases hvi with ⟨_, _, rfl⟩; rfl

private theorem zsRefineKind_noHdrOf {r_ro : RegionId} {ref : ZSBranchRef} {k : ZSRKind}
    (hk : zsIsHdrOf r_ro k = false) :
    zsIsHdrOf r_ro (zsRefineKind k ref) = false := by
  cases ref with
  | scalLe _ hi =>
    cases k with
    | scal s => cases s <;> dsimp only [zsRefineKind] <;> first | rfl | (split <;> rfl)
    | _ => exact hk
  | scalGe _ lo =>
    cases k with
    | scal s => cases s <;> dsimp only [zsRefineKind] <;> first | rfl | (split <;> rfl)
    | _ => exact hk
  | scalLeShiftedCap _ r h =>
    cases k with
    | scal s => cases s <;> dsimp only [zsRefineKind] <;> first | rfl | (split <;> rfl)
    | _ => exact hk
  | ptrNonNull _ r =>
    cases k with
    | optPtr r' => dsimp only [zsRefineKind]; split <;> rfl
    | _ => exact hk
  | hdrNonNull _ r off =>
    cases k with
    | optHdr r' off' =>
      dsimp only [zsRefineKind]; split
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨rfl, _⟩; exact hk
      · exact hk
    | _ => exact hk
  | ptrStrictInReg _ r =>
    cases k with
    | ptr _ _ => dsimp only [zsRefineKind]; split <;> rfl
    | _ => exact hk
  | ptrGeLo _ r lo =>
    cases k with
    | ptr _ b => cases b <;> dsimp only [zsRefineKind] <;> first | rfl | (split <;> rfl)
    | _ => exact hk
  | ptrLePeer _ _ => exact hk
  | ptrRoom _ r n =>
    cases k with
    | ptr _ b => cases b <;> dsimp only [zsRefineKind] <;> first | rfl | (split <;> rfl)
    | _ => exact hk

private theorem zsApplyBranchRefs_noHdrOf {r_ro : RegionId} {nv : Nat} {env : Trie ZSVarInfo}
    {isH : Trie Bool} (refs : List ZSBranchRef) (h : ZSEnvNoHdrOf r_ro nv env isH) :
    ZSEnvNoHdrOf r_ro nv (zsApplyBranchRefs env refs) isH := by
  induction refs generalizing env with
  | nil => exact h
  | cons ref refs ih =>
    apply ih; intro k hk hnot vi hfd
    dsimp only [zsApplyBranchRef] at hfd
    cases hfd0 : env.find? ref.lvl with
    | none => rw [hfd0] at hfd; exact h k hk hnot vi hfd
    | some vi0 =>
      rw [hfd0] at hfd
      cases hrl : ref with
      | ptrLePeer l peer =>
        rw [hrl] at hfd; dsimp only [ZSBranchRef.lvl] at hfd
        rw [Trie.find?_insert] at hfd
        by_cases heq : k = l
        · subst k; simp only [↓reduceIte, Option.some.injEq] at hfd
          subst hfd; rw [hrl] at hfd0; exact h _ hk hnot vi0 hfd0
        · simp only [heq, ↓reduceIte] at hfd; exact h k hk hnot vi hfd
      | _ =>
        rw [hrl] at hfd; dsimp only [ZSBranchRef.lvl] at hfd
        rw [Trie.find?_insert] at hfd
        by_cases heq : k = ref.lvl
        · rw [hrl] at heq; dsimp only [ZSBranchRef.lvl] at heq
          subst k; simp only [↓reduceIte, Option.some.injEq] at hfd
          subst hfd; rw [hrl] at hfd0; dsimp only [ZSBranchRef.lvl] at hfd0
          dsimp only; exact zsRefineKind_noHdrOf (h _ hk hnot vi0 hfd0)
        · rw [hrl] at heq; dsimp only [ZSBranchRef.lvl] at heq
          simp only [heq, ↓reduceIte] at hfd
          exact h k hk hnot vi hfd

private theorem zsApplyAddrRef_noHdrOf {r_ro : RegionId} {nv : Nat} {env : Trie ZSVarInfo}
    {isH : Trie Bool} (h : ZSEnvNoHdrOf r_ro nv env isH) {lvl? : Option Nat}
    {refK? : Option ZSRKind} (href : ∀ rk, refK? = some rk → zsIsHdrOf r_ro rk = false) :
    ZSEnvNoHdrOf r_ro nv (zsApplyAddrRef env lvl? refK?) isH := by
  cases lvl? with
  | none => cases refK? <;> exact h
  | some l =>
    cases refK? with
    | none => exact h
    | some rk =>
      intro k hk hnot vi hfd
      dsimp only [zsApplyAddrRef] at hfd; rw [Trie.find?_insert] at hfd
      by_cases heq : k = l
      · subst k; simp only [↓reduceIte, Option.some.injEq] at hfd
        subst hfd; exact href rk rfl
      · simp only [heq, ↓reduceIte] at hfd
        exact h k hk hnot vi hfd

private theorem zsCheckHomogPtrSpan_eq_slot {sd : ZSStructDesc} {lo hi step : Nat}
    {ck : ZSCellKind} (h : zsCheckHomogPtrSpan sd lo hi step = some ck) :
    ck = sd.slotKind (lo / 8) := by
  unfold zsCheckHomogPtrSpan at h
  split at h
  · dsimp only at h
    cases hck : sd.slotKind (lo / 8) <;> rw [hck] at h <;> dsimp only at h
    · cases h
    all_goals
      split at h
      · cases h; rfl
      · split at h
        · split at h <;> cases h; rfl
        · cases h
  · cases h

private theorem zsCheckLoadAddr_noHdrOf {cfg : ZSCfg} {r_ro : RegionId}
    (hCfgNoHdr : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
      ∀ q, zsIsHdrOf r_ro (.ofCellKind (sd.slotKind q)) = false)
    {t : Ty} {ak resK : ZSRKind} {refK? : Option ZSRKind}
    (hld : zsCheckLoadAddr cfg t ak = some (resK, refK?)) :
    zsIsHdrOf r_ro resK = false ∧ (∀ rk, refK? = some rk → zsIsHdrOf r_ro rk = false) := by
  unfold zsCheckLoadAddr at hld
  cases ak with
  | hdr r lo hi step =>
    dsimp only at hld
    split at hld
    · next hr =>
      cases hsd : cfg.struct? r with
      | none =>
        rw [hsd] at hld; dsimp only at hld
        split at hld <;> cases hld; exact ⟨rfl, fun _ h => by cases h⟩
      | some sd =>
        rw [hsd] at hld; dsimp only at hld
        split at hld
        · cases hld; exact ⟨rfl, fun _ h => by cases h⟩
        · split at hld
          · cases hhom : zsCheckHomogPtrSpan sd lo hi step with
            | none => rw [hhom] at hld; cases hld
            | some ck =>
              rw [hhom] at hld; cases hld
              refine ⟨?_, fun _ h => by cases h⟩
              rw [zsCheckHomogPtrSpan_eq_slot hhom]
              exact hCfgNoHdr r hr sd hsd (lo / 8)
          · cases hld
    · cases hld
  | ptr r bnd =>
    cases bnd with
    | tail h hi =>
      dsimp only at hld
      split at hld
      · cases hsd : cfg.struct? r with
        | none => rw [hsd] at hld; cases hld; exact ⟨rfl, fun _ h => by cases h⟩
        | some sd =>
          rw [hsd] at hld
          dsimp only at hld; split at hld <;> cases hld; exact ⟨rfl, fun _ h => by cases h⟩
      · cases hld
    | _ => dsimp only at hld; split at hld <;> cases hld; exact ⟨rfl, fun _ h => by cases h⟩
  | optPtr r | optPtrOff r =>
    dsimp only at hld; split at hld <;> cases hld; exact ⟨rfl, fun _ h => by cases h; rfl⟩
  | scal _ | optHdr _ _ | shiftedBase _ _ | wrapLimit _ => cases hld

private theorem zsCheckStoreAddr_refNoHdrOf {cfg : ZSCfg} {r_ro : RegionId}
    {t : Ty} {vk ak : ZSRKind} {refK? : Option ZSRKind}
    (hst : zsCheckStoreAddr cfg t vk ak = some refK?) :
    ∀ rk, refK? = some rk → zsIsHdrOf r_ro rk = false := by
  unfold zsCheckStoreAddr at hst
  cases ak with
  | hdr r lo hi step =>
    dsimp only at hst
    split at hst
    · cases hsd : cfg.struct? r with
      | none => rw [hsd] at hst; dsimp only at hst; split at hst <;> cases hst; intro _ h; cases h
      | some sd =>
        rw [hsd] at hst; dsimp only at hst
        split at hst
        · split at hst <;> cases hst; intro _ h; cases h
        · split at hst
          · cases hhom : zsCheckHomogPtrSpan sd lo hi step with
            | none => rw [hhom] at hst; cases hst
            | some _ =>
              rw [hhom] at hst; dsimp only at hst; split at hst <;> cases hst; intro _ h; cases h
          · cases hst
    · cases hst
  | ptr r bnd =>
    cases bnd with
    | tail h hi =>
      dsimp only at hst
      split at hst
      · cases hsd : cfg.struct? r with
        | none => rw [hsd] at hst; cases hst; intro _ h; cases h
        | some sd =>
          rw [hsd] at hst; dsimp only at hst; split at hst <;> cases hst; intro _ h; cases h
      · cases hst
    | _ => dsimp only at hst; split at hst <;> cases hst; intro _ h; cases h
  | optPtr _ | optPtrOff _ =>
    dsimp only at hst; split at hst <;> cases hst; intro _ h; cases h; rfl
  | scal _ | optHdr _ _ | shiftedBase _ _ | wrapLimit _ => cases hst

/-! ## 3. Invariant-Carrying Frames, Callee Spec & Existential-Fuel Lock-Step -/

private inductive ZSEntriesRelInv (cfg : ZSCfg) (sigs : ZSSigLookup) (hints : ZSBlockHints)
    (retKinds : List ZSRKind) (r_ro : RegionId) (ls_chk : List (List ZSLabelSpec))
    (nv_f : Nat) (env_f : Trie ZSVarInfo) (isH_f : Trie Bool) {rs : List Ty} :
    List ((_ts : List Ty) × TFlat rs) → List ZSLabelSpec → Prop where
  | nil : ZSEntriesRelInv cfg sigs hints retKinds r_ro ls_chk nv_f env_f isH_f [] []
  | cons {ts : List Ty} (b : TFlat rs) (ks : List ZSRKind)
      {rest_e : List ((_ts : List Ty) × TFlat rs)} {rest_s : List ZSLabelSpec}
      (hlen : ks.length = ts.length)
      (hks_no : ∀ k ∈ ks, zsIsHdrOf r_ro k = false)
      (hchk : ∃ hid hid', zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk
        (nv_f + ts.length) (zsInsertRKinds env_f nv_f ks) hid b false = some hid')
      (hno : zsNoHdrI64Flat (nv_f + ts.length) (zsInsertBools isH_f nv_f ts.length false) b = true)
      (hrest : ZSEntriesRelInv cfg sigs hints retKinds r_ro ls_chk nv_f env_f isH_f rest_e rest_s) :
      ZSEntriesRelInv cfg sigs hints retKinds r_ro ls_chk nv_f env_f isH_f
        (⟨ts, b⟩ :: rest_e) ((ts, ks) :: rest_s)

private inductive ZSFramesRelInv (cfg : ZSCfg) (sigs : ZSSigLookup) (hints : ZSBlockHints)
    (retKinds : List ZSRKind) (r_ro : RegionId) (ρ₁ ρ₂ : Placement) {rs : List Ty} :
    List (GroupFrame rs) → List (GroupFrame rs) → List (List ZSLabelSpec) → Prop where
  | nil : ZSFramesRelInv cfg sigs hints retKinds r_ro ρ₁ ρ₂ [] [] []
  | cons (entries : List ((_ts : List Ty) × TFlat rs))
      (vs₁ vs₂ : List ((t : Ty) × Val t)) (specs : List ZSLabelSpec)
      (rest₁ rest₂ : List (GroupFrame rs)) (rest_chk : List (List ZSLabelSpec))
      (nv_f : Nat) (env_f : Trie ZSVarInfo) (isH_f : Trie Bool)
      (henv : ZSEnvRel cfg ρ₁ ρ₂ nv_f env_f vs₁ vs₂)
      (hh2 : ZSEnvNoHdrOf r_ro nv_f env_f isH_f)
      (hent : ZSEntriesRelInv cfg sigs hints retKinds r_ro (specs :: rest_chk)
        nv_f env_f isH_f entries specs)
      (hrest : ZSFramesRelInv cfg sigs hints retKinds r_ro ρ₁ ρ₂ rest₁ rest₂ rest_chk) :
      ZSFramesRelInv cfg sigs hints retKinds r_ro ρ₁ ρ₂
        (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂) (specs :: rest_chk)

private theorem zsEntriesRelInv_len {cfg sigs hints retKinds r_ro ls_chk nv_f env_f isH_f rs}
    {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List ZSLabelSpec}
    (h : ZSEntriesRelInv cfg sigs hints retKinds r_ro ls_chk nv_f env_f isH_f entries specs) :
    entries.length = specs.length := by
  induction h with | nil => rfl | cons _ _ _ _ _ _ _ ih => simp [ih]

private theorem zsEntriesRelInv_append {cfg sigs hints retKinds r_ro ls_chk nv_f env_f isH_f rs}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {s1 s2 : List ZSLabelSpec}
    (h1 : ZSEntriesRelInv cfg sigs hints retKinds r_ro ls_chk nv_f env_f isH_f e1 s1)
    (h2 : ZSEntriesRelInv cfg sigs hints retKinds r_ro ls_chk nv_f env_f isH_f e2 s2) :
    ZSEntriesRelInv cfg sigs hints retKinds r_ro ls_chk nv_f env_f isH_f (e1 ++ e2) (s1 ++ s2) := by
  induction h1 with
  | nil => exact h2
  | cons b ks hlen hks hchk hno _ ih =>
    simp only [List.cons_append]; exact .cons b ks hlen hks hchk hno ih

private theorem zsEntriesRelInv_listGet? {cfg sigs hints retKinds r_ro ls_chk nv_f env_f isH_f rs}
    {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List ZSLabelSpec}
    (h : ZSEntriesRelInv cfg sigs hints retKinds r_ro ls_chk nv_f env_f isH_f entries specs) :
    ∀ {idx : Nat} {ts : List Ty} {ks : List ZSRKind},
      listGet? specs idx = some (ts, ks) →
      ∃ b : TFlat rs, listGet? entries idx = some ⟨ts, b⟩ ∧
        ks.length = ts.length ∧ (∀ k ∈ ks, zsIsHdrOf r_ro k = false) ∧
        (∃ hid_b hid_b', zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk
          (nv_f + ts.length) (zsInsertRKinds env_f nv_f ks) hid_b b false = some hid_b') ∧
        zsNoHdrI64Flat (nv_f + ts.length) (zsInsertBools isH_f nv_f ts.length false) b = true := by
  induction h with
  | nil => intro idx _ _ hg; cases idx <;> cases hg
  | cons b ks hlen hks hchk hno _ ih =>
    intro idx ts' ks' hg
    cases idx with
    | zero =>
      dsimp only [LeanQbe.T.listGet?, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩; exact ⟨b, rfl, hlen, hks, hchk, hno⟩
    | succ j => exact ih hg

private theorem zsPushLabelSpecs_acc_inv (hints : ZSBlockHints) :
    ∀ (sig : List (List Ty)) (hid : Nat) (acc : List ZSLabelSpec),
      zsPushLabelSpecs hints sig hid acc = (zsPushLabelSpecs hints sig hid []).map (· ++ acc)
  | [], _, _ => rfl
  | ts :: rest, hid, acc => by
      dsimp only [zsPushLabelSpecs]
      cases hints.find? hid <;> (dsimp only; split <;> try rfl) <;> (
        rw [zsPushLabelSpecs_acc_inv hints rest (hid + 1) (_ :: acc),
          zsPushLabelSpecs_acc_inv hints rest (hid + 1) [_]]
        cases zsPushLabelSpecs hints rest (hid + 1) [] <;> simp [List.append_assoc])

private theorem zsRelocCheckBlocksAux_entriesRelInv {cfg : ZSCfg} {sigs : ZSSigLookup}
    {hints : ZSBlockHints} {retKinds : List ZSRKind} {r_ro : RegionId} {rs : List Ty}
    {ls_chk : List (List ZSLabelSpec)} {nv : Nat} {env : Trie ZSVarInfo} {isH : Trie Bool}
    (hhints_no : ∀ hid ks, hints.find? hid = some ks → ∀ k ∈ ks, zsIsHdrOf r_ro k = false) :
    ∀ {sig : List (List Ty)} {bodies : TBlocks rs sig}
      {frame : List ZSLabelSpec} {hid curHid hid' : Nat},
      zsPushLabelSpecs hints sig hid [] = some frame →
      zsRelocCheckBlocksAux cfg sigs hints retKinds ls_chk nv env hid curHid bodies false =
        some hid' →
      zsNoHdrI64Blocks nv isH bodies = true →
      ZSEntriesRelInv cfg sigs hints retKinds r_ro ls_chk nv env isH (pushTBlocks bodies []) frame
  | [], .nil, _, _, _, _, hps, _, _ => by
      dsimp only [zsPushLabelSpecs] at hps; cases hps; exact .nil
  | ts :: rest, .cons b bs, frame, hid, curHid, hid', hps, hb, hno => by
      dsimp only [zsPushLabelSpecs] at hps
      simp only [zsRelocCheckBlocksAux] at hb
      simp only [zsNoHdrI64Blocks, Bool.and_eq_true] at hno
      have hstep : ∀ (ks : List ZSRKind),
          (∀ k ∈ ks, zsIsHdrOf r_ro k = false) →
          (if (ks.length == ts.length) = true then
            zsPushLabelSpecs hints rest (hid + 1) [(ts, ks)] else none) = some frame →
          (if (ks.length == ts.length) = true then
            match zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk (nv + ts.length)
                (zsInsertRKinds env nv ks) curHid b false with
            | some nextHid =>
                zsRelocCheckBlocksAux cfg sigs hints retKinds ls_chk nv env
                  (hid + 1) nextHid bs false
            | none => none
          else none) = some hid' →
          ZSEntriesRelInv cfg sigs hints retKinds r_ro ls_chk nv env isH
            (pushTBlocks (TBlocks.cons (ts := ts) b bs) []) frame := by
        intro ks hks_no hps' hb'
        split at hps'
        · next hlen =>
          simp only [hlen, ↓reduceIte] at hb'
          rw [zsPushLabelSpecs_acc_inv hints rest (hid + 1) [(ts, ks)]] at hps'
          cases hps0 : zsPushLabelSpecs hints rest (hid + 1) [] with
          | none => rw [hps0] at hps'; cases hps'
          | some frame0 =>
            rw [hps0] at hps'; simp only [Option.map_some, Option.some.injEq] at hps'; subst hps'
            cases hb1 : zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk (nv + ts.length)
                (zsInsertRKinds env nv ks) curHid b false with
            | none => rw [hb1] at hb'; cases hb'
            | some nextHid =>
              rw [hb1] at hb'
              have hih := zsRelocCheckBlocksAux_entriesRelInv hhints_no hps0 hb' hno.2
              change ZSEntriesRelInv cfg sigs hints retKinds r_ro ls_chk nv env isH
                (pushTBlocks bs [⟨ts, b⟩]) (frame0 ++ [(ts, ks)])
              rw [pushTBlocks_append bs [⟨ts, b⟩]]
              exact zsEntriesRelInv_append hih
                (.cons b ks (beq_iff_eq.mp hlen) hks_no ⟨curHid, nextHid, hb1⟩ hno.1 .nil)
        · cases hps'
      cases hfd : hints.find? hid with
      | some ks => rw [hfd] at hps hb; exact hstep ks (hhints_no hid ks hfd) hps hb
      | none =>
        rw [hfd] at hps hb
        exact hstep (ts.map fun _ => .scal .any)
          (fun k hk => by simp only [List.mem_map] at hk; rcases hk with ⟨_, _, rfl⟩; rfl) hps hb

private theorem zsFramesRelInv_lookup {cfg sigs hints retKinds r_ro ρ₁ ρ₂ rs}
    {ls₁ ls₂ : List (GroupFrame rs)} {ls_chk : List (List ZSLabelSpec)}
    (hfr : ZSFramesRelInv cfg sigs hints retKinds r_ro ρ₁ ρ₂ ls₁ ls₂ ls_chk) :
    ∀ {j : Nat} {ts : List Ty} {ks : List ZSRKind},
      zsLookupLabelSpec ls_chk j = some (ts, ks) →
      ∃ (b : TFlat rs) (vs_tgt₁ vs_tgt₂ : List ((t : Ty) × Val t))
        (ls_tgt₁ ls_tgt₂ : List (GroupFrame rs)) (ls_tgt_chk : List (List ZSLabelSpec))
        (nv_f : Nat) (env_f : Trie ZSVarInfo) (isH_f : Trie Bool) (hid_b hid_b' : Nat),
        lookupLabel ls₁ j = some ⟨ts, b, vs_tgt₁, ls_tgt₁⟩ ∧
        lookupLabel ls₂ j = some ⟨ts, b, vs_tgt₂, ls_tgt₂⟩ ∧
        ks.length = ts.length ∧ (∀ k ∈ ks, zsIsHdrOf r_ro k = false) ∧
        ZSEnvRel cfg ρ₁ ρ₂ nv_f env_f vs_tgt₁ vs_tgt₂ ∧
        ZSEnvNoHdrOf r_ro nv_f env_f isH_f ∧
        ZSFramesRelInv cfg sigs hints retKinds r_ro ρ₁ ρ₂ ls_tgt₁ ls_tgt₂ ls_tgt_chk ∧
        zsRelocCheckFlatAux cfg sigs hints retKinds ls_tgt_chk (nv_f + ts.length)
          (zsInsertRKinds env_f nv_f ks) hid_b b false = some hid_b' ∧
        zsNoHdrI64Flat (nv_f + ts.length) (zsInsertBools isH_f nv_f ts.length false) b = true := by
  induction hfr with
  | nil => intro j _ _ hlk; cases hlk
  | cons entries vs₁ vs₂ specs rest₁ rest₂ rest_chk nv_f env_f isH_f henv_f hh2_f hent hrest ih =>
    intro j ts ks hlk
    have hlen := zsEntriesRelInv_len hent
    dsimp only [zsLookupLabelSpec] at hlk; dsimp only [lookupLabel]; rw [hlen]
    by_cases hlt : j < specs.length
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      obtain ⟨b, hget, hklen, hks_no, ⟨hid_b, hid_b', hbchk⟩, hbno⟩ :=
        zsEntriesRelInv_listGet? hent hlk
      rw [hget]
      exact ⟨b, vs₁, vs₂, ⟨entries, vs₁⟩ :: rest₁, ⟨entries, vs₂⟩ :: rest₂, specs :: rest_chk,
        nv_f, env_f, isH_f, hid_b, hid_b', rfl, rfl, hklen, hks_no, henv_f, hh2_f,
        .cons entries vs₁ vs₂ specs rest₁ rest₂ rest_chk nv_f env_f isH_f henv_f hh2_f hent hrest,
        hbchk, hbno⟩
    · simp only [hlt, ↓reduceIte] at hlk ⊢; exact ih hlk

public section

/-- Invariant-carrying existential-fuel callee contract (`ZSMemRel ∧ Inv`) paired with
`zsNoHdrI64Flat` forbidding `i64` pointer-slot overwrites on struct region `r_ro`. -/
structure ZSCalleeSpecAnyInv (cfg : ZSCfg) (sigs : ZSSigLookup) (M : Module)
    (r_ro : RegionId) (Inv : Placement → Placement → Mem 64 → Mem 64 → Prop) : Prop where
  cfgNoHdr : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
    ∀ q, zsIsHdrOf r_ro (.ofCellKind (sd.slotKind q)) = false
  sigsNoRet : ∀ f sig, sig ∈ sigs f → ∀ k ∈ sig.retKinds, zsIsHdrOf r_ro k = false
  storeInv : ∀ {ρ₁ ρ₂}, ZSGoodPair cfg ρ₁ ρ₂ →
    ∀ {t : Ty} {vi ai : ZSVarInfo} {refK? : Option ZSRKind}
      {v₁ v₂ : Val t} {a₁ a₂ : BitVec 64} {m₁ m₂ : Mem 64} {i₁ i₂ : Int},
      zsCheckStoreAddr cfg t vi.kind ai.kind = some refK? →
      (t = i64 → zsIsHdrOf r_ro ai.kind = false) →
      ZSValRel cfg ρ₁ ρ₂ vi.kind t v₁ v₂ →
      ZSValRel cfg ρ₁ ρ₂ ai.kind i64 a₁ a₂ →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      Inv ρ₁ ρ₂ m₁ m₂ →
      m₁.loadInt a₁ t.bytes = some i₁ →
      m₂.loadInt a₂ t.bytes = some i₂ →
      Inv ρ₁ ρ₂ (storeMem m₁ t a₁ v₁) (storeMem m₂ t a₂ v₂)
  callees : ∀ (f : Sym) (as bs : List Ty) (body : Func as bs) (sig : ZSSig),
    lookupFn M f as bs = some body →
    sig ∈ sigs f →
    (∃ hints,
      zsRelocCheckFlat cfg sigs hints (as := as) sig (reifyFunc body) false = true ∧
      zsNoHdrI64Flat as.length (zsInsertBoolList Trie.empty 0 (sig.argKinds.map (zsIsHdrOf r_ro)))
        (reifyFunc body) = true ∧
      (∀ hid ks, hints.find? hid = some ks → ∀ k ∈ ks, zsIsHdrOf r_ro k = false)) ∨
    (∀ (ρ₁ ρ₂ : Placement), ZSGoodPair cfg ρ₁ ρ₂ →
      ∀ (fuel₁ : Nat) (args₁ args₂ : Tup Val as) (m₁ m₂ : Mem 64)
        (r₁ : Tup Val bs) (m₁' : Mem 64),
        ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds as args₁ args₂ →
        ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
        Inv ρ₁ ρ₂ m₁ m₂ →
        interpFlat M fuel₁ [] (pushTup args₁ []) (reifyFunc body) m₁ = .ok r₁ m₁' →
        (∀ f₂, interpFlat M f₂ [] (pushTup args₂ []) (reifyFunc body) m₂ ≠ .ub) →
        ∃ fuel₂ r₂ m₂',
          interpFlat M fuel₂ [] (pushTup args₂ []) (reifyFunc body) m₂ = .ok r₂ m₂' ∧
          ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds bs r₁ r₂ ∧
          ZSMemRel cfg ρ₁ ρ₂ m₁' m₂' ∧
          Inv ρ₁ ρ₂ m₁' m₂')

/-- Invariant-carrying existential-fuel lock-step simulation for `zsRelocCheckFlatAux`. -/
private theorem zsRelocCheckFlatAux_anyFuel_inv {cfg : ZSCfg} {sigs : ZSSigLookup} {M : Module}
    {r_ro : RegionId} {Inv : Placement → Placement → Mem 64 → Mem 64 → Prop}
    (hcal : ZSCalleeSpecAnyInv cfg sigs M r_ro Inv)
    {ρ₁ ρ₂ : Placement} (hgood : ZSGoodPair cfg ρ₁ ρ₂) :
    ∀ (fuel₁ : Nat) {rs : List Ty} {retKinds : List ZSRKind} {hints : ZSBlockHints}
      {ls_chk : List (List ZSLabelSpec)} {ls₁ ls₂ : List (GroupFrame rs)}
      {nv : Nat} {env : Trie ZSVarInfo} {isH : Trie Bool}
      {vs₁ vs₂ : List ((t : Ty) × Val t)}
      {hid hid' : Nat} {tf : TFlat rs} {m₁ m₂ : Mem 64}
      {r₁ : Tup Val rs} {m₁' : Mem 64},
      (∀ hid_h ks, hints.find? hid_h = some ks → ∀ k ∈ ks, zsIsHdrOf r_ro k = false) →
      ZSFramesRelInv cfg sigs hints retKinds r_ro ρ₁ ρ₂ ls₁ ls₂ ls_chk →
      ZSEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSEnvNoHdrOf r_ro nv env isH →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      Inv ρ₁ ρ₂ m₁ m₂ →
      zsRelocCheckFlatAux cfg sigs hints retKinds ls_chk nv env hid tf false = some hid' →
      zsNoHdrI64Flat nv isH tf = true →
      interpFlat M fuel₁ ls₁ vs₁ tf m₁ = .ok r₁ m₁' →
      (∀ f₂, interpFlat M f₂ ls₂ vs₂ tf m₂ ≠ .ub) →
      ∃ fuel₂ r₂ m₂', interpFlat M fuel₂ ls₂ vs₂ tf m₂ = .ok r₂ m₂' ∧
        ZSTupValRel cfg ρ₁ ρ₂ retKinds rs r₁ r₂ ∧
        ZSMemRel cfg ρ₁ ρ₂ m₁' m₂' ∧
        Inv ρ₁ ρ₂ m₁' m₂'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _ =>
    by cases h1
  | fuel₁ + 1, rs, retKinds, hints, ls_chk, ls₁, ls₂, nv, env, isH, vs₁, vs₂, hid, hid', tf,
      m₁, m₂, r₁, m₁', hhints_no, hfr, henv, hh2, hm, hinv, hchk, hno, h1, hne2 => by
      have hvp := hgood.toValidPair
      cases tf with
      | let_ op k =>
        rename_i ts
        dsimp only [interpFlat] at h1; dsimp only [zsRelocCheckFlatAux] at hchk
        simp only [zsNoHdrI64Flat] at hno
        peel1 h1 => opR₁ hop1
        have hne_step : ∀ f₂, (match evalOp vs₂ op with
            | some opR₂ => interpFlat M f₂ ls₂ (pushTup opR₂ vs₂) k m₂
            | none => .ub) ≠ .ub := fun f₂ => hne2 (f₂ + 1)
        cases hop2 : evalOp vs₂ op with
        | none => exact absurd rfl (by have := hne_step 0; rwa [hop2] at this)
        | some opR₂ =>
          peel1 hchk => vis hcop
          split at hchk
          · next hlen =>
            obtain ⟨_, henv'⟩ := zsCheckOp_sound hvp henv op hcop hop1 hop2
            have hh2' : ZSEnvNoHdrOf r_ro (nv + ts.length) (zsInsertVarInfos env nv vis)
                (zsInsertBools isH nv ts.length (zsNoHdrI64Args nv isH op.args)) := by
              intro k' hk' hnot vi' hfd
              rw [zsInsertBools_find?] at hnot; rw [zsInsertVarInfos_find?] at hfd
              have hvl : vis.length = ts.length := beq_iff_eq.mp hlen
              by_cases hge : nv ≤ k'
              · simp only [hge, hk', and_self, ↓reduceIte] at hnot
                simp only [hge, show k' < nv + vis.length by omega, and_self, ↓reduceDIte,
                  Option.some.injEq] at hfd
                subst hfd
                have hno_args : zsNoHdrI64Args nv isH op.args = false := by
                  cases hb : zsNoHdrI64Args nv isH op.args
                  · rfl
                  · exact False.elim (hnot (congrArg some hb))
                exact zsCheckOp_noHdrOf hh2 op hcop hno_args _ (List.getElem_mem _)
              · simp only [hge, false_and, ↓reduceIte, ↓reduceDIte] at hnot hfd
                exact hh2 k' (by omega) hnot vi' hfd
            obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
              zsRelocCheckFlatAux_anyFuel_inv hcal hgood fuel₁ hhints_no hfr henv' hh2' hm hinv
                hchk hno h1 (fun f => by have := hne_step f; rwa [hop2] at this)
            exact ⟨f₂ + 1, r₂, m₂', by dsimp only [interpFlat]; rw [hop2]; exact hr₂,
              hret, hm', hinv'⟩
          · cases hchk
      | load t a k =>
        dsimp only [interpFlat] at h1; dsimp only [zsRelocCheckFlatAux] at hchk
        simp only [zsNoHdrI64Flat] at hno
        peel1 h1 => a₁ ha1; peel1 h1 => v₁ hl1
        have hne0 := hne2 1; dsimp only [interpFlat] at hne0
        peel1 hne0 => a₂ ha2; peel1 hne0 => v₂ hl2
        peel1 hchk => ai hai
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        peel1 hchk => p hld; rcases p with ⟨resK, refK?⟩
        have ha_rel := (zsArgInfo_sound henv hai ha1 ha2).1
        obtain ⟨hv_rel, href⟩ := zs_load_reloc_sound hgood hm hld ha_rel hl1 hl2
        have henv1 := zs_applyAddrRef_sound henv ha1 ha2 href
        obtain ⟨hres_no, href_no⟩ := zsCheckLoadAddr_noHdrOf hcal.cfgNoHdr hld
        have hh2_1 := zsApplyAddrRef_noHdrOf (lvl? := zsArgLevel? nv a) hh2 href_no
        have hh2' : ZSEnvNoHdrOf r_ro (nv + 1)
            ((zsApplyAddrRef env (zsArgLevel? nv a) refK?).insert nv (.ofKind resK))
            (isH.insert nv false) := by
          intro k' hk' hnot vi' hfd
          rw [Trie.find?_insert] at hnot hfd
          by_cases heq : k' = nv
          · subst k'; simp only [↓reduceIte, Option.some.injEq] at hfd
            subst hfd; exact hres_no
          · simp only [heq, ↓reduceIte] at hnot hfd
            exact hh2_1 k' (by omega) hnot vi' hfd
        obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
          zsRelocCheckFlatAux_anyFuel_inv hcal hgood fuel₁ hhints_no hfr
            (henv1.push_ofKind hv_rel) hh2' hm hinv hchk hno h1
            (fun f => by
              have h := hne2 (f + 1); dsimp only [interpFlat] at h
              rw [ha2] at h; dsimp only at h; rwa [hl2] at h)
        exact ⟨f₂ + 1, r₂, m₂',
          by dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hl2]; exact hr₂,
          hret, hm', hinv'⟩
      | store v a k =>
        rename_i t
        dsimp only [interpFlat] at h1; dsimp only [zsRelocCheckFlatAux] at hchk
        simp only [zsNoHdrI64Flat, Bool.and_eq_true] at hno
        peel1 h1 => v₁ hv1; peel1 h1 => a₁ ha1; peel1 h1 => m₁_s hs1
        have hne0 := hne2 1; dsimp only [interpFlat] at hne0
        peel1 hne0 => v₂ hv2; peel1 hne0 => a₂ ha2; peel1 hne0 => m₂_s hs2
        peel1 hchk => vi hvi; peel1 hchk => ai hai
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        peel1 hchk => refK? hst
        have hv_rel := (zsArgInfo_sound henv hvi hv1 hv2).1
        have ha_rel := (zsArgInfo_sound henv hai ha1 ha2).1
        obtain ⟨hm', href⟩ := zs_store_reloc_sound hgood hm hst hv_rel ha_rel hs1 hs2
        have hno_i64 : t = i64 → zsIsHdrOf r_ro ai.kind = false := fun ht => by
          subst ht; have h1 := hno.1
          simp only [beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at h1
          exact zsArgInfo_noHdrOf hh2 hai h1
        have hinv_s := hcal.storeInv hgood hst hno_i64 hv_rel ha_rel hm hinv hs1 hs2
        have henv' := zs_applyAddrRef_sound henv ha1 ha2 href
        have hh2' := zsApplyAddrRef_noHdrOf (lvl? := zsArgLevel? nv a) hh2
          (zsCheckStoreAddr_refNoHdrOf hst)
        obtain ⟨f₂, r₂, m₂', hr₂, hret, hm'', hinv''⟩ :=
          zsRelocCheckFlatAux_anyFuel_inv hcal hgood fuel₁ hhints_no hfr henv' hh2' hm' hinv_s
            hchk hno.2 h1
            (fun f => by
              have h := hne2 (f + 1); dsimp only [interpFlat] at h
              rw [hv2, ha2] at h; dsimp only at h; rwa [hs2] at h)
        exact ⟨f₂ + 1, r₂, m₂',
          by dsimp only [interpFlat]; rw [hv2, ha2]; dsimp only; rw [hs2]; exact hr₂,
          hret, hm'', hinv''⟩
      | call f bs args k =>
        dsimp only [interpFlat] at h1; dsimp only [zsRelocCheckFlatAux] at hchk
        simp only [zsNoHdrI64Flat] at hno
        peel1 h1 => vargs₁ ha1; peel1 h1 => calleeBody hlook
        cases hc1 : interpFlat M fuel₁ [] (pushTup vargs₁ []) (reifyFunc calleeBody) m₁ with
        | outOfFuel | ub | exit _ _ _ => rw [hc1] at h1; cases h1
        | ok rets₁ m_mid₁ =>
          rw [hc1] at h1
          have hne0 := hne2 1; dsimp only [interpFlat] at hne0
          peel1 hne0 => vargs₂ ha2
          cases hfd : (sigs f).find? fun sig =>
              sig.retKinds.length == bs.length &&
                zsCheckArgSubtypes cfg nv env args sig.argKinds with
          | none => rw [hfd] at hchk; cases hchk
          | some sig =>
            rw [hfd] at hchk
            have hsig_mem : sig ∈ sigs f := List.mem_of_find?_eq_some hfd
            have hpred := List.find?_some hfd
            simp only [Bool.and_eq_true, beq_iff_eq] at hpred
            have hargs_rel := zsCheckArgSubtypes_sound hvp henv hpred.2 ha1 ha2
            have hne_c2 : ∀ fc,
                interpFlat M fc [] (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ ≠ .ub := by
              intro fc hub
              have h := hne2 (fc + 1); dsimp only [interpFlat] at h
              rw [ha2] at h; dsimp only at h; rw [hlook] at h; dsimp only at h
              rw [hub] at h; exact h rfl
            have hcall_res : ∃ fc₂ rets₂ m_mid₂,
                interpFlat M fc₂ [] (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ =
                  .ok rets₂ m_mid₂ ∧
                ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds bs rets₁ rets₂ ∧
                ZSMemRel cfg ρ₁ ρ₂ m_mid₁ m_mid₂ ∧
                Inv ρ₁ ρ₂ m_mid₁ m_mid₂ := by
              rcases hcal.callees f _ bs calleeBody sig hlook hsig_mem with
                ⟨hints_c, hc_chk, hc_no, hc_hno⟩ | hsem
              · dsimp only [zsRelocCheckFlat] at hc_chk
                split at hc_chk
                · next hlen_a =>
                  obtain ⟨_, hc_aux⟩ := Option.isSome_iff_exists.mp hc_chk
                  have hh2_c := zsEnvNoHdrOf_init r_ro sig.argKinds
                  simp only [Bool.and_eq_true, beq_iff_eq] at hlen_a
                  rw [hlen_a.1] at hh2_c
                  exact zsRelocCheckFlatAux_anyFuel_inv hcal hgood fuel₁ hc_hno .nil
                    (ZSEnvRel.init hargs_rel) hh2_c hm hinv hc_aux hc_no hc1 hne_c2
                · cases hc_chk
              · exact hsem ρ₁ ρ₂ hgood fuel₁ vargs₁ vargs₂ m₁ m₂ rets₁ m_mid₁
                  hargs_rel hm hinv hc1 hne_c2
            obtain ⟨fc₂, rets₂, m_mid₂, hc2, hrets_rel, hm_mid, hinv_mid⟩ := hcall_res
            have hne_k2 : ∀ fk, interpFlat M fk ls₂ (pushTup rets₂ vs₂) k m_mid₂ ≠ .ub := by
              intro fk hub
              let fm := max fc₂ fk
              have hc2m : interpFlat M fm [] (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ =
                  .ok rets₂ m_mid₂ := by
                rw [interpFlat_mono (Nat.le_max_left fc₂ fk) (by rw [hc2]; intro h; cases h), hc2]
              have hk2m : interpFlat M fm ls₂ (pushTup rets₂ vs₂) k m_mid₂ = .ub := by
                rw [interpFlat_mono (Nat.le_max_right fc₂ fk) (by rw [hub]; intro h; cases h), hub]
              have h := hne2 (fm + 1); dsimp only [interpFlat] at h
              rw [ha2] at h; dsimp only at h; rw [hlook] at h; dsimp only at h
              rw [hc2m] at h; dsimp only at h; rw [hk2m] at h; exact h rfl
            have henv' := ZSEnvRel.pushRKinds henv hrets_rel
            have hh2' := zsEnvNoHdrOf_pushFalse hh2 (hcal.sigsNoRet f sig hsig_mem)
            rw [hpred.1] at hh2'
            obtain ⟨fk₂, r₂, m₂', hk2, hret, hm', hinv'⟩ :=
              zsRelocCheckFlatAux_anyFuel_inv hcal hgood fuel₁ hhints_no hfr henv' hh2'
                hm_mid hinv_mid hchk hno h1 hne_k2
            let fm := max fc₂ fk₂
            have hc2m : interpFlat M fm [] (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ =
                .ok rets₂ m_mid₂ := by
              rw [interpFlat_mono (Nat.le_max_left fc₂ fk₂) (by rw [hc2]; intro h; cases h), hc2]
            have hk2m : interpFlat M fm ls₂ (pushTup rets₂ vs₂) k m_mid₂ = .ok r₂ m₂' := by
              rw [interpFlat_mono (Nat.le_max_right fc₂ fk₂) (by rw [hk2]; intro h; cases h), hk2]
            exact ⟨fm + 1, r₂, m₂', by
              dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hlook]; dsimp only
              rw [hc2m]; exact hk2m, hret, hm', hinv'⟩
      | jnz c t e =>
        dsimp only [interpFlat] at h1; dsimp only [zsRelocCheckFlatAux] at hchk
        simp only [zsNoHdrI64Flat, Bool.and_eq_true] at hno
        peel1 h1 => b₁ hc1
        have hne0 := hne2 1; dsimp only [interpFlat] at hne0
        peel1 hne0 => b₂ hc2
        peel1 hchk => ci hci
        split at hchk
        · next hsc =>
          obtain ⟨hcv, hcb, _⟩ := zsArgInfo_sound henv hci hc1 hc2
          have hb_eq : b₁ = b₂ := by
            cases hk : ci.kind <;> rw [hk] at hsc hcv
            · exact hcv.1
            all_goals cases hsc
          subst hb_eq
          obtain ⟨ht_refs, hf_refs, hkb⟩ := hcb rfl
          simp only [cast_eq] at ht_refs hf_refs hkb
          cases hkn : ci.knownBool with
          | some b =>
            rw [hkn] at hchk; have hb_val : b₁ = b := hkb b hkn; subst hb_val
            cases b₁ with
            | true =>
              dsimp only at hchk h1; split at hchk
              · obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
                  zsRelocCheckFlatAux_anyFuel_inv hcal hgood fuel₁ hhints_no hfr
                    (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.trueRefs env henv (ht_refs rfl))
                    (zsApplyBranchRefs_noHdrOf ci.trueRefs hh2) hm hinv hchk hno.1 h1
                    (fun f => by
                      have h := hne2 (f + 1)
                      dsimp only [interpFlat] at h; rwa [hc2] at h)
                exact ⟨f₂ + 1, r₂, m₂', by dsimp only [interpFlat]; rw [hc2]; exact hr₂,
                  hret, hm', hinv'⟩
              · cases hchk
            | false =>
              dsimp only at hchk h1; split at hchk
              · obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
                  zsRelocCheckFlatAux_anyFuel_inv hcal hgood fuel₁ hhints_no hfr
                    (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.falseRefs env henv (hf_refs rfl))
                    (zsApplyBranchRefs_noHdrOf ci.falseRefs hh2) hm hinv hchk hno.2 h1
                    (fun f => by
                      have h := hne2 (f + 1)
                      dsimp only [interpFlat] at h; rwa [hc2] at h)
                exact ⟨f₂ + 1, r₂, m₂', by dsimp only [interpFlat]; rw [hc2]; exact hr₂,
                  hret, hm', hinv'⟩
              · cases hchk
          | none =>
            rw [hkn] at hchk; dsimp only at hchk; peel1 hchk => hid1 ht
            cases b₁ with
            | true =>
              dsimp only at h1
              obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
                zsRelocCheckFlatAux_anyFuel_inv hcal hgood fuel₁ hhints_no hfr
                  (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.trueRefs env henv (ht_refs rfl))
                  (zsApplyBranchRefs_noHdrOf ci.trueRefs hh2) hm hinv ht hno.1 h1
                  (fun f => by have h := hne2 (f + 1); dsimp only [interpFlat] at h; rwa [hc2] at h)
              exact ⟨f₂ + 1, r₂, m₂', by dsimp only [interpFlat]; rw [hc2]; exact hr₂,
                hret, hm', hinv'⟩
            | false =>
              dsimp only at h1
              obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
                zsRelocCheckFlatAux_anyFuel_inv hcal hgood fuel₁ hhints_no hfr
                  (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.falseRefs env henv (hf_refs rfl))
                  (zsApplyBranchRefs_noHdrOf ci.falseRefs hh2) hm hinv hchk hno.2 h1
                  (fun f => by have h := hne2 (f + 1); dsimp only [interpFlat] at h; rwa [hc2] at h)
              exact ⟨f₂ + 1, r₂, m₂', by dsimp only [interpFlat]; rw [hc2]; exact hr₂,
                hret, hm', hinv'⟩
        · cases hchk
      | jump j args =>
        rename_i ts
        dsimp only [interpFlat] at h1; dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => vargs₁ ha1
        have hne0 := hne2 1; dsimp only [interpFlat] at hne0
        peel1 hne0 => vargs₂ ha2
        peel1 hchk => spec hlk; rcases spec with ⟨ts', ks⟩
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true, Ty.listBeq_iff_eq] at hcond
          rcases hcond with ⟨rfl, hsub⟩
          obtain ⟨b, vs_tgt₁, vs_tgt₂, ls_tgt₁, ls_tgt₂, ls_tgt_chk, nv_f, env_f, isH_f,
            hid_b, hid_b', hll1, hll2, hklen, hks_no, henv_f, hh2_f, hfr_tgt, hbchk, hbno⟩ :=
            zsFramesRelInv_lookup hfr hlk
          rw [hll1] at h1; dsimp only at h1
          cases hdec : listTyDecEq ts ts with
          | isFalse hne => exact False.elim (hne rfl)
          | isTrue _ =>
            rw [hdec] at h1; dsimp only at h1
            have hargs_rel := zsCheckArgSubtypes_sound hvp henv hsub ha1 ha2
            have henv_tgt := ZSEnvRel.pushRKinds henv_f hargs_rel
            have hh2_tgt := zsEnvNoHdrOf_pushFalse hh2_f hks_no
            rw [hklen] at hh2_tgt
            obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
              zsRelocCheckFlatAux_anyFuel_inv hcal hgood fuel₁ hhints_no hfr_tgt henv_tgt hh2_tgt
                hm hinv hbchk hbno h1
                (fun f => by
                  have h := hne2 (f + 1); dsimp only [interpFlat] at h
                  rw [ha2] at h; dsimp only at h; rw [hll2] at h; dsimp only at h
                  rwa [hdec] at h)
            exact ⟨f₂ + 1, r₂, m₂', by
              dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hll2]; dsimp only
              rw [hdec]; exact hr₂, hret, hm', hinv'⟩
        · cases hchk
      | ret vs' =>
        dsimp only [interpFlat] at h1; dsimp only [zsRelocCheckFlatAux] at hchk
        peel1 h1 => rets₁ ha1; cases h1
        have hne0 := hne2 1; dsimp only [interpFlat] at hne0
        peel1 hne0 => rets₂ ha2
        split at hchk
        · next hcond =>
          simp only [Bool.and_eq_true] at hcond
          exact ⟨1, rets₂, m₂, by dsimp only [interpFlat]; rw [ha2],
            zsCheckArgSubtypes_sound hvp henv hcond.2 ha1 ha2, hm, hinv⟩
        · cases hchk
      | group bodies k =>
        dsimp only [interpFlat] at h1; dsimp only [zsRelocCheckFlatAux] at hchk
        simp only [zsNoHdrI64Flat, Bool.and_eq_true] at hno
        peel1 hchk => frame hps; peel1 hchk => hid2 hb
        have hent := zsRelocCheckBlocksAux_entriesRelInv hhints_no hps hb hno.1
        have hfr' := ZSFramesRelInv.cons (pushTBlocks bodies []) vs₁ vs₂ frame ls₁ ls₂
          ls_chk nv env isH henv hh2 hent hfr
        obtain ⟨f₂, r₂, m₂', hr₂, hret, hm', hinv'⟩ :=
          zsRelocCheckFlatAux_anyFuel_inv hcal hgood fuel₁ hhints_no hfr' henv hh2 hm hinv
            hchk hno.2 h1 (fun f => hne2 (f + 1))
        exact ⟨f₂ + 1, r₂, m₂', hr₂, hret, hm', hinv'⟩
      | roAddr _ _ | fnAddr _ _ | callTable _ _ _ _ _ | callInd _ _ _ _
      | stackalloc _ _ _ _ _ => cases hchk
      | exit _ args =>
        dsimp only [interpFlat] at h1
        cases he : evalArgs vs₁ args <;> rw [he] at h1 <;> cases h1
      | hlt => dsimp only [interpFlat] at h1; cases h1

/-- Invariant-carrying function-level existential-fuel lock-step across any `ZSGoodPair`. -/
@[expose] def ZSFnLockstepGoodAnyInv (cfg : ZSCfg) (M : Module) (fn : Fn) (sig : ZSSig)
    (Inv : Placement → Placement → Mem 64 → Mem 64 → Prop) : Prop :=
  ∀ (ρ₁ ρ₂ : Placement), ZSGoodPair cfg ρ₁ ρ₂ →
    ∀ (fuel₁ : Nat) (args₁ args₂ : Tup Val fn.as) (m₁ m₂ : Mem 64)
      (r₁ : Tup Val fn.rs) (m₁' : Mem 64),
      ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂ →
      ZSMemRel cfg ρ₁ ρ₂ m₁ m₂ →
      Inv ρ₁ ρ₂ m₁ m₂ →
      interpFn M fuel₁ fn args₁ m₁ = .ok r₁ m₁' →
      (∀ f₂, interpFn M f₂ fn args₂ m₂ ≠ .ub) →
      ∃ fuel₂ r₂ m₂', interpFn M fuel₂ fn args₂ m₂ = .ok r₂ m₂' ∧
        ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
        ZSMemRel cfg ρ₁ ρ₂ m₁' m₂' ∧
        Inv ρ₁ ρ₂ m₁' m₂'

theorem zsFnRelocCheck_anyFuel_inv {cfg : ZSCfg} {sigs : ZSSigLookup} {M : Module}
    {r_ro : RegionId} {Inv : Placement → Placement → Mem 64 → Mem 64 → Prop}
    (hcal : ZSCalleeSpecAnyInv cfg sigs M r_ro Inv) {fn : Fn} {hints : ZSBlockHints} {sig : ZSSig}
    (hchk : zsFnRelocCheck cfg sigs hints sig fn = true)
    (hno : zsFnNoHdrI64 r_ro sig fn = true)
    (hhints_no : ∀ hid ks, hints.find? hid = some ks → ∀ k ∈ ks, zsIsHdrOf r_ro k = false) :
    ZSFnLockstepGoodAnyInv cfg M fn sig Inv := by
  intro ρ₁ ρ₂ hg fuel₁ args₁ args₂ m₁ m₂ r₁ m₁' hargs hm hinv h1 hne2
  dsimp only [zsFnRelocCheck, zsFuncRelocCheck, zsRelocCheckFlat] at hchk
  split at hchk
  · next hlen =>
    obtain ⟨_, haux⟩ := Option.isSome_iff_exists.mp hchk
    have hh2 := zsEnvNoHdrOf_init r_ro sig.argKinds
    simp only [Bool.and_eq_true, beq_iff_eq] at hlen
    rw [hlen.1] at hh2
    exact zsRelocCheckFlatAux_anyFuel_inv hcal hg fuel₁ hhints_no .nil
      (ZSEnvRel.init hargs) hh2 hm hinv haux hno h1 hne2
  · cases hchk

/-- Return-only invariant-carrying `V_mid` chaining (supports `.optPtrOff` struct slots initialized
to `0#64` AND arbitrary `Inv`!). -/
theorem ZSFnLockstepGoodAnyInv.to_validPair_mid_ret {cfg : ZSCfg} {M : Module} {fn : Fn}
    {sig : ZSSig} {Inv : Placement → Placement → Mem 64 → Mem 64 → Prop}
    (hlock : ZSFnLockstepGoodAnyInv cfg M fn sig Inv)
    (hN : cfg.numRegions ≤ 16)
    (hfrs : cfg.fieldRangesScalar = true)
    (hShMem : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
      ∀ q hh r', sd.slotKind q = .shiftedBase r' hh → hh < 2 ^ 40)
    (hShArg : ∀ k ∈ sig.argKinds, zsShOk k)
    (hCapArg : ∀ k ∈ sig.argKinds,
      match k with | .scal (.baseCap _ _) | .scal (.invBaseCap _) => False | _ => True)
    (hTrArg : ∀ k ∈ sig.argKinds, ZSRKind.isTransitive k = true)
    (hTrRet : ∀ k ∈ sig.retKinds, ZSRKind.isTransitive k = true)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair cfg ρ₁ ρ₂)
    {fuel₁ : Nat} {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val fn.rs} {m₁' : Mem 64}
    (hargs : ZSTupValRel cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    (hInitOpt : ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd → ∀ q r',
      sd.slotKind q = .optPtrOff r' →
      loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) = some 0#64 ∧
      loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) = some 0#64)
    (hInv_mid : ∀ (ρm : Placement),
      ZSValidPlacement cfg ρm → (∀ r < cfg.numRegions, ρm.size r = ρ₁.size r) →
      ZSMemRel cfg ρ₁ ρm m₁ (zsRelocMem cfg ρ₁ ρm m₁) →
      ZSMemRel cfg ρm ρ₂ (zsRelocMem cfg ρ₁ ρm m₁) m₂ →
      Inv ρ₁ ρm m₁ (zsRelocMem cfg ρ₁ ρm m₁) ∧ Inv ρm ρ₂ (zsRelocMem cfg ρ₁ ρm m₁) m₂)
    (h1 : interpFn M fuel₁ fn args₁ m₁ = .ok r₁ m₁')
    (hno_ub : ∀ (ρ : Placement) (args : Tup Val fn.as) (m : Mem 64),
      ZSValidPlacement cfg ρ →
      (∀ r < cfg.numRegions, ρ₁.size r = ρ.size r) →
      ZSTupValRel cfg ρ₁ ρ sig.argKinds fn.as args₁ args →
      ZSMemRel cfg ρ₁ ρ m₁ m →
      ∀ f, interpFn M f fn args m ≠ .ub) :
    ∃ fuel₂ r₂ m₂',
      interpFn M fuel₂ fn args₂ m₂ = .ok r₂ m₂' ∧
      ZSTupValRel cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ := by
  obtain ⟨ρm, hVm, hsz_m1, _, hge40, hfitM, _, _, hG1, hG2⟩ :=
    ZSGoodPair.exists_mid hN hvp.valid₁ hvp.valid₂ hvp.sameSize
  have hsz_1m : ∀ r < cfg.numRegions, ρ₁.size r = ρm.size r := fun r hr => (hsz_m1 r hr).symm
  let args_m := zsRelocTup ρ₁ ρm sig.argKinds fn.as args₁
  let m_m := zsRelocMem cfg ρ₁ ρm m₁
  have hargs_1m : ZSTupValRel cfg ρ₁ ρm sig.argKinds fn.as args₁ args_m :=
    zsRelocTup_rel hge40 hfitM hargs hShArg hCapArg
  obtain ⟨hm_1m, hopt_m⟩ := zsRelocMem_rel_opt hvp.valid₁ hVm hge40 hfitM hsz_1m hfrs hShMem hm
  have hargs_m2 : ZSTupValRel cfg ρm ρ₂ sig.argKinds fn.as args_m args₂ :=
    ZSTupValRel.trans hvp.valid₁ hsz_m1 (List.all_eq_true.mpr hTrArg)
      (ZSTupValRel.symm hsz_1m hargs_1m) hargs
  have hm_m2 : ZSMemRel cfg ρm ρ₂ m_m m₂ :=
    ZSMemRel.trans_opt hvp.valid₁ hsz_m1 (ZSMemRel.symm hsz_1m hm_1m) hm
      fun r hr sd hsd q r' hck => by
        obtain ⟨h01, h02⟩ := hInitOpt r hr sd hsd q r' hck
        exact ⟨0#64, hopt_m r hr sd hsd q r' hck h01, h01, h02⟩
  obtain ⟨hinv_1m, hinv_m2⟩ := hInv_mid ρm hVm hsz_m1 hm_1m hm_m2
  have hne_m : ∀ f, interpFn M f fn args_m m_m ≠ .ub :=
    hno_ub ρm args_m m_m hVm hsz_1m hargs_1m hm_1m
  have hne_2 : ∀ f, interpFn M f fn args₂ m₂ ≠ .ub :=
    hno_ub ρ₂ args₂ m₂ hvp.valid₂ hvp.sameSize hargs hm
  obtain ⟨fm, rm, mm', hrun_m, hr_1m, _, _⟩ :=
    hlock ρ₁ ρm hG1 fuel₁ args₁ args_m m₁ m_m r₁ m₁' hargs_1m hm_1m hinv_1m h1 hne_m
  obtain ⟨f₂, r₂, m₂', hrun_2, hr_m2, _, _⟩ :=
    hlock ρm ρ₂ hG2 fm args_m args₂ m_m m₂ rm mm' hargs_m2 hm_m2 hinv_m2 hrun_m hne_2
  exact ⟨f₂, r₂, m₂', hrun_2,
    ZSTupValRel.trans hVm hsz_1m (List.all_eq_true.mpr hTrRet) hr_1m hr_m2⟩

end

#assert_std3 zsIsHdrOf
#assert_std3 zsNoHdrI64Arg
#assert_std3 zsNoHdrI64Args
#assert_std3 zsInsertBools
#assert_std3 zsInsertBoolList
#assert_std3 zsNoHdrI64Flat
#assert_std3 zsNoHdrI64Blocks
#assert_std3 zsFnNoHdrI64
#assert_std3 ZSCalleeSpecAnyInv
#assert_std3 ZSFnLockstepGoodAnyInv
#assert_std3 zsFnRelocCheck_anyFuel_inv
#assert_std3 ZSFnLockstepGoodAnyInv.to_validPair_mid_ret

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuelInv
