/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocMemLemmas
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Logic.BvBitTactics

/-!
# Environment Relation and Operation Soundness (`RelocOpLemmas`)

Defines `BranchRefHolds` and `RelocEnvRel` linking the checker's `Trie VarInfo` environment with
lock-step runtime value stacks `vs₁, vs₂`, and proves:
- `argInfo_sound`, `checkArgSubtypes_sound`, `checkAllScalArgs_sound`
- `RelocEnvRel.push`, `RelocEnvRel.insertVarInfos`, `RelocEnvRel.insertRKinds`, `RelocEnvRel.init`
- `RelocEnvRel.applyBranchRefs`, `RelocEnvRel.applyAddrRef`
- Ext-4 `2^k ∣ δ` low-bit extract & high-bit alignment masking (`checkAndPtrMask_sound`)
- `checkAddPtrScal_sound`, `checkCmpBits_sound`, and `checkOp_sound` for all 64 `OpCode`s.
-/

set_option autoImplicit false

namespace LeanQbe.T

@[expose] public section

/-! ## 1. Runtime Level Lookup, `BranchRefHolds`, and `RelocEnvRel` -/

/-- Look up a runtime value by de Bruijn level `lvl` in value stack `vs` of height `nv`. -/
def lookupLvl (vs : List ((t : Ty) × Val t)) (nv : Nat) (t : Ty) (lvl : Nat) : Option (Val t) :=
  lookupV vs t (nv - 1 - lvl)

/-- Semantic validity of a single `BranchRef` on two lock-step value stacks `(vs₁, vs₂)`. -/
def BranchRefHolds (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (nv : Nat)
    (vs₁ vs₂ : List ((t : Ty) × Val t)) : BranchRef → Prop
  | .scalLe lvl hi =>
      lvl < nv ∧ ∀ n (v₁ v₂ : BitVec n),
        lookupLvl vs₁ nv (.bits n) lvl = some v₁ →
        lookupLvl vs₂ nv (.bits n) lvl = some v₂ →
        v₁.toNat ≤ hi
  | .scalGe lvl lo =>
      lvl < nv ∧ ∀ n (v₁ v₂ : BitVec n),
        lookupLvl vs₁ nv (.bits n) lvl = some v₁ →
        lookupLvl vs₂ nv (.bits n) lvl = some v₂ →
        lo ≤ v₁.toNat
  | .ptrNonNull lvl r bnd =>
      lvl < nv ∧ r < cfg.numRegions ∧ ∀ (v₁ v₂ : BitVec 64),
        lookupLvl vs₁ nv i64 lvl = some v₁ →
        lookupLvl vs₂ nv i64 lvl = some v₂ →
        ValRel cfg ρ₁ ρ₂ (.optPtr r bnd) i64 v₁ v₂ →
        ValRel cfg ρ₁ ρ₂ (.ptr r (.bnd 0 (if bnd then 0 else relocSlack))) i64 v₁ v₂
  | .hdrNonNull lvl r off =>
      lvl < nv ∧ r < cfg.numRegions ∧ ∀ (v₁ v₂ : BitVec 64),
        lookupLvl vs₁ nv i64 lvl = some v₁ →
        lookupLvl vs₂ nv i64 lvl = some v₂ →
        ValRel cfg ρ₁ ρ₂ (.optHdr r off) i64 v₁ v₂ →
        ValRel cfg ρ₁ ρ₂ (.hdr r off off 0) i64 v₁ v₂
  | .ptrStrictInReg lvl r =>
      lvl < nv ∧ r < cfg.numRegions ∧ ∀ (v₁ v₂ : BitVec 64),
        lookupLvl vs₁ nv i64 lvl = some v₁ →
        lookupLvl vs₂ nv i64 lvl = some v₂ →
        (∃ b, ValRel cfg ρ₁ ρ₂ (.ptr r b) i64 v₁ v₂) →
        ValRel cfg ρ₁ ρ₂ (.ptr r .strictInReg) i64 v₁ v₂
  | .ptrGeLo lvl r lo =>
      lvl < nv ∧ r < cfg.numRegions ∧ ∀ (v₁ v₂ : BitVec 64),
        lookupLvl vs₁ nv i64 lvl = some v₁ →
        lookupLvl vs₂ nv i64 lvl = some v₂ →
        ∀ lo' sl, ValRel cfg ρ₁ ρ₂ (.ptr r (.bnd lo' sl)) i64 v₁ v₂ →
        ValRel cfg ρ₁ ρ₂ (.ptr r (.bnd (max lo' lo) sl)) i64 v₁ v₂
  | .codePtrNonNull lvl as bs aks rks =>
      lvl < nv ∧ ∀ (v₁ v₂ : BitVec 64),
        lookupLvl vs₁ nv i64 lvl = some v₁ →
        lookupLvl vs₂ nv i64 lvl = some v₂ →
        ValRel cfg ρ₁ ρ₂ (.optCodePtr as bs aks rks) i64 v₁ v₂ →
        ValRel cfg ρ₁ ρ₂ (.codePtr as bs aks rks) i64 v₁ v₂

/-- Relation linking checker environment `(nv, env)` with lock-step runtime stacks `(vs₁, vs₂)`. -/
structure RelocEnvRel (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (nv : Nat)
    (env : Trie VarInfo) (vs₁ vs₂ : List ((t : Ty) × Val t)) : Prop where
  len₁ : vs₁.length = nv
  len₂ : vs₂.length = nv
  entry : ∀ lvl < nv, ∀ vi, env.find? lvl = some vi →
    ∃ (t : Ty) (v₁ v₂ : Val t),
      listGet? vs₁ (nv - 1 - lvl) = some ⟨t, v₁⟩ ∧
      listGet? vs₂ (nv - 1 - lvl) = some ⟨t, v₂⟩ ∧
      ValRel cfg ρ₁ ρ₂ vi.kind t v₁ v₂ ∧
      (∀ (h : t = .bool),
        (cast (congrArg Val h) v₁ = true →
          ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (cast (congrArg Val h) v₁ = false →
          ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (∀ kb, vi.knownBool = some kb → cast (congrArg Val h) v₁ = kb))

end

/-! ## 2. Basic Stack, `castTy`, and `RelocEnvRel` Structural Lemmas -/

private theorem castTy_self {f : Ty → Type} : ∀ (t : Ty) (x : f t), castTy t t x = some x
  | .bool, _ => rfl
  | .bits _, _ => by dsimp only [castTy]; exact dite_eq_left rfl
  | .float _, _ => by dsimp only [castTy]; exact dite_eq_left rfl
  | .pair a1 b1, _ => by
    dsimp only [castTy]
    cases tyDecEq a1 a1 <;> cases tyDecEq b1 b1 <;> first | contradiction | rfl

public theorem castTy_eq_some_iff {f : Ty → Type} {a b : Ty} {x : f a} {y : f b} :
    castTy a b x = some y ↔ ∃ h : a = b, h ▸ x = y := by
  constructor
  · intro h
    cases a with
    | bool =>
      cases b with
      | bool => cases h; exact ⟨rfl, rfl⟩
      | bits _ | float _ | pair _ _ => cases h
    | bits m =>
      cases b with
      | bits n =>
        dsimp only [castTy] at h
        by_cases hmn : m = n
        · subst hmn; rw [dite_eq_left rfl] at h; cases h; exact ⟨rfl, rfl⟩
        · rw [dite_eq_right hmn] at h; cases h
      | bool | float _ | pair _ _ => cases h
    | float f1 =>
      cases b with
      | float f2 =>
        dsimp only [castTy] at h
        by_cases hfg : f1 = f2
        · subst hfg; rw [dite_eq_left rfl] at h; cases h; exact ⟨rfl, rfl⟩
        · rw [dite_eq_right hfg] at h; cases h
      | bool | bits _ | pair _ _ => cases h
    | pair a1 b1 =>
      cases b with
      | pair a2 b2 =>
        dsimp only [castTy] at h
        cases h1 : tyDecEq a1 a2 with
        | isFalse _ => rw [h1] at h; cases h
        | isTrue ha =>
          cases h2 : tyDecEq b1 b2 with
          | isFalse _ => rw [h1, h2] at h; cases h
          | isTrue hb =>
            subst ha hb; rw [h1, h2] at h; cases h; exact ⟨rfl, rfl⟩
      | bool | bits _ | float _ => cases h
  · rintro ⟨rfl, rfl⟩; exact castTy_self a x

private theorem lookupV_of_listGet? {vs : List ((t : Ty) × Val t)} {t : Ty} {idx : Nat}
    {v : Val t} (h : listGet? vs idx = some ⟨t, v⟩) : lookupV vs t idx = some v := by
  unfold lookupV; rw [h]; exact castTy_self t v

private theorem lookupV_some_of_listGet? {vs : List ((t : Ty) × Val t)} {t t' : Ty} {idx : Nat}
    {v : Val t} {v' : Val t'} (hg : listGet? vs idx = some ⟨t, v⟩)
    (hl : lookupV vs t' idx = some v') : ∃ h : t = t', h ▸ v = v' := by
  unfold lookupV at hl; rw [hg] at hl
  exact castTy_eq_some_iff.mp hl

private theorem succ_sub_sub_eq {nv lvl : Nat} (hl : lvl < nv) :
    nv + 1 - 1 - lvl = (nv - 1 - lvl) + 1 := by
  rw [Nat.add_sub_cancel, Nat.sub_right_comm]
  exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hl)).symm

private theorem idx_sub_lt_and_inv {nv i : Nat} (hi : i < nv) :
    nv - 1 - i < nv ∧ nv - 1 - (nv - 1 - i) = i :=
  ⟨Nat.lt_of_le_of_lt (Nat.sub_le (nv - 1) i)
    (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi) (Nat.zero_lt_succ 0)),
   Nat.sub_sub_self (Nat.le_sub_one_of_lt hi)⟩

public theorem lookupLvl_cons_lt {vs : List ((t : Ty) × Val t)} {nv : Nat} {x : (t : Ty) × Val t}
    {t : Ty} {lvl : Nat} (hl : lvl < nv) :
    lookupLvl (x :: vs) (nv + 1) t lvl = lookupLvl vs nv t lvl := by
  unfold lookupLvl lookupV
  rw [succ_sub_sub_eq hl]; rfl

public theorem BranchRefHolds.push {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} {x₁ x₂ : (t : Ty) × Val t} {ref : BranchRef}
    (h : BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) :
    BranchRefHolds cfg ρ₁ ρ₂ (nv + 1) (x₁ :: vs₁) (x₂ :: vs₂) ref := by
  cases ref with
  | scalLe _ _ | scalGe _ _ =>
    have hlt := h.1
    refine ⟨Nat.lt_succ_of_lt hlt, fun n v₁ v₂ h1 h2 => ?_⟩
    rw [lookupLvl_cons_lt hlt] at h1 h2; exact h.2 n v₁ v₂ h1 h2
  | ptrNonNull _ _ _ | hdrNonNull _ _ _ | ptrStrictInReg _ _ | ptrGeLo _ _ _ =>
    have hlt := h.1
    refine ⟨Nat.lt_succ_of_lt hlt, h.2.1, fun v₁ v₂ h1 h2 => ?_⟩
    rw [lookupLvl_cons_lt hlt] at h1 h2; exact h.2.2 v₁ v₂ h1 h2
  | codePtrNonNull _ _ _ _ _ =>
    have hlt := h.1
    refine ⟨Nat.lt_succ_of_lt hlt, fun v₁ v₂ h1 h2 => ?_⟩
    rw [lookupLvl_cons_lt hlt] at h1 h2; exact h.2 v₁ v₂ h1 h2

public theorem RelocEnvRel.push {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {t : Ty} {v₁ v₂ : Val t} {vi : VarInfo}
    (hval : ValRel cfg ρ₁ ρ₂ vi.kind t v₁ v₂)
    (hrefs : ∀ (h : t = .bool),
      (cast (congrArg Val h) v₁ = true →
        ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (cast (congrArg Val h) v₁ = false →
        ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
      (∀ kb, vi.knownBool = some kb → cast (congrArg Val h) v₁ = kb)) :
    RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (env.insert nv vi) (⟨t, v₁⟩ :: vs₁) (⟨t, v₂⟩ :: vs₂) where
  len₁ := by simp [henv.len₁]
  len₂ := by simp [henv.len₂]
  entry := fun lvl hlvl vi' hfind => by
    rw [Trie.find?_insert] at hfind
    by_cases heq : lvl = nv
    · subst lvl
      simp only [↓reduceIte, Option.some.injEq] at hfind
      subst hfind
      rw [Nat.add_sub_cancel, Nat.sub_self]
      refine ⟨t, v₁, v₂, rfl, rfl, hval, fun hb => ?_⟩
      exact ⟨fun ht ref hr => (hrefs hb).1 ht ref hr |>.push,
        fun hf ref hr => (hrefs hb).2.1 hf ref hr |>.push,
        (hrefs hb).2.2⟩
    · simp only [heq, ↓reduceIte] at hfind
      have hlt : lvl < nv := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlvl) heq
      obtain ⟨t', x₁, x₂, hg1, hg2, hvr, hbr⟩ := henv.entry lvl hlt vi' hfind
      rw [succ_sub_sub_eq hlt]
      refine ⟨t', x₁, x₂, hg1, hg2, hvr, fun hb => ?_⟩
      exact ⟨fun ht ref hr => (hbr hb).1 ht ref hr |>.push,
        fun hf ref hr => (hbr hb).2.1 hf ref hr |>.push,
        (hbr hb).2.2⟩

public theorem RelocEnvRel.push_ofKind {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {t : Ty} {v₁ v₂ : Val t} {k : RKind} (hval : ValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (env.insert nv (.ofKind k)) (⟨t, v₁⟩ :: vs₁) (⟨t, v₂⟩ :: vs₂) :=
  henv.push hval (fun _ => ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ h => by cases h)⟩)

public theorem RelocEnvRel.pushRKinds {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} :
    ∀ {ts : List Ty} {ks : List RKind} {nv : Nat} {env : Trie VarInfo}
      {vs₁ vs₂ : List ((t : Ty) × Val t)} {xs₁ xs₂ : Tup Val ts},
      RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂ →
      RelocEnvRel cfg ρ₁ ρ₂ (nv + ts.length) (insertRKinds env nv ks)
        (pushTup xs₁ vs₁) (pushTup xs₂ vs₂)
  | [], [], _, _, _, _, (), (), henv, _ => henv
  | _ :: ts, k :: ks, nv, env, vs₁, vs₂, (x₁, xs₁), (x₂, xs₂), henv, ⟨hv, htl⟩ => by
      have hstep := henv.push_ofKind hv
      have hrec := RelocEnvRel.pushRKinds hstep htl
      have hlen : nv + 1 + ts.length = nv + (ts.length + 1) :=
        (Nat.add_right_comm nv 1 ts.length).trans (Nat.add_assoc nv ts.length 1)
      dsimp only [insertRKinds, pushTup, List.length_cons]
      rw [← hlen]
      exact hrec

public theorem RelocEnvRel.init {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {ts : List Ty} {ks : List RKind}
    {args₁ args₂ : Tup Val ts} (hargs : TupValRel cfg ρ₁ ρ₂ ks ts args₁ args₂) :
    RelocEnvRel cfg ρ₁ ρ₂ ts.length (insertRKinds .empty 0 ks)
      (pushTup args₁ []) (pushTup args₂ []) := by
  have hempty : RelocEnvRel cfg ρ₁ ρ₂ 0 .empty [] [] :=
    ⟨rfl, rfl, fun lvl h => absurd h (Nat.not_lt_zero _)⟩
  have h := RelocEnvRel.pushRKinds hempty hargs
  rw [Nat.zero_add] at h
  exact h

public theorem RelocEnvRel.pushVarInfos_ofKind {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} :
    ∀ {ts : List Ty} {nv : Nat} {env : Trie VarInfo}
      {vs₁ vs₂ : List ((t : Ty) × Val t)} {xs : Tup Val ts},
      RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      RelocEnvRel cfg ρ₁ ρ₂ (nv + ts.length)
        (insertVarInfos env nv (ts.map fun _ => .ofKind (.scal .any)))
        (pushTup xs vs₁) (pushTup xs vs₂)
  | [], _, _, _, _, (), henv => henv
  | t :: ts, nv, env, vs₁, vs₂, (x, xs), henv => by
      have hval : ValRel cfg ρ₁ ρ₂ (.scal .any) t x x := ⟨rfl, by cases t <;> trivial⟩
      have hstep := henv.push_ofKind hval
      have hrec := RelocEnvRel.pushVarInfos_ofKind hstep (xs := xs)
      have hlen : nv + 1 + ts.length = nv + (ts.length + 1) :=
        (Nat.add_right_comm nv 1 ts.length).trans (Nat.add_assoc nv ts.length 1)
      dsimp only [List.map_cons, insertVarInfos, pushTup, List.length_cons]
      rw [← hlen]
      exact hrec

public theorem evalArg_some_of_argInfo {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {t : Ty} {a : Arg K t} {vi : VarInfo} (hai : argInfo nv env t a = some vi)
    {v₁ : Val t} (he₁ : evalArg vs₁ a = some v₁) :
    ∃ v₂, evalArg vs₂ a = some v₂ := by
  cases a with
  | imm c => exact ⟨c, rfl⟩
  | var idx =>
    dsimp only [argInfo] at hai
    by_cases hlt : (idx : Nat) < nv
    · simp only [hlt, ↓reduceIte] at hai
      obtain ⟨hlvl, hidx_eq⟩ := idx_sub_lt_and_inv hlt
      obtain ⟨t', x₁, x₂, hg1, hg2, _, _⟩ := henv.entry (nv - 1 - idx) hlvl vi hai
      rw [hidx_eq] at hg1 hg2
      obtain ⟨ht1, _⟩ := lookupV_some_of_listGet? hg1 he₁
      subst ht1
      exact ⟨x₂, lookupV_of_listGet? hg2⟩
    · simp only [hlt, ↓reduceIte] at hai; cases hai

public theorem evalArgs_some_of_checkArgSubtypes {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {ks : List RKind} {v₁ : Tup Val ts},
      checkArgSubtypes cfg nv env args ks = true →
      evalArgs vs₁ args = some v₁ →
      ∃ v₂, evalArgs vs₂ args = some v₂
  | [], (), [], (), _, _ => ⟨(), rfl⟩
  | [], (), _ :: _, (), hchk, _ => by cases hchk
  | _ :: _, (_, _), [], (_, _), hchk, _ => by cases hchk
  | t :: _, (a, as), k :: ks, (x₁, xs₁), hchk, he₁ => by
      dsimp only [checkArgSubtypes] at hchk
      peel1 hchk => vi hai
      simp only [Bool.and_eq_true] at hchk
      dsimp only [evalArgs] at he₁ ⊢
      peel1 he₁ => a₁ ha1; peel1 he₁ => as₁ has1
      obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
      obtain ⟨as₂, has2⟩ := evalArgs_some_of_checkArgSubtypes henv hchk.2 has1
      exact ⟨(a₂, as₂), by simp [ha2, has2]⟩

public theorem evalArgs_some_of_checkAllScalArgs {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {v₁ : Tup Val ts},
      checkAllScalArgs nv env args = true →
      evalArgs vs₁ args = some v₁ →
      ∃ v₂, evalArgs vs₂ args = some v₂
  | [], (), (), _, _ => ⟨(), rfl⟩
  | t :: _, (a, as), (x₁, xs₁), hchk, he₁ => by
      dsimp only [checkAllScalArgs] at hchk
      peel1 hchk => vi hai
      simp only [Bool.and_eq_true] at hchk
      dsimp only [evalArgs] at he₁ ⊢
      peel1 he₁ => a₁ ha1; peel1 he₁ => as₁ has1
      obtain ⟨a₂, ha2⟩ := evalArg_some_of_argInfo henv hai ha1
      obtain ⟨as₂, has2⟩ := evalArgs_some_of_checkAllScalArgs henv hchk.2 has1
      exact ⟨(a₂, as₂), by simp [ha2, has2]⟩

public theorem argInfo_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {t : Ty} {a : Arg K t} {vi : VarInfo} (hai : argInfo nv env t a = some vi)
    {v₁ v₂ : Val t} (he₁ : evalArg vs₁ a = some v₁) (he₂ : evalArg vs₂ a = some v₂) :
    ValRel cfg ρ₁ ρ₂ vi.kind t v₁ v₂ ∧
      (∀ lvl, argLevel? nv a = some lvl →
        lvl < nv ∧ lookupLvl vs₁ nv t lvl = some v₁ ∧ lookupLvl vs₂ nv t lvl = some v₂) ∧
      (∀ (h : t = .bool),
        (cast (congrArg Val h) v₁ = true →
          ∀ ref ∈ vi.trueRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (cast (congrArg Val h) v₁ = false →
          ∀ ref ∈ vi.falseRefs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) ∧
        (∀ kb, vi.knownBool = some kb → cast (congrArg Val h) v₁ = kb)) := by
  cases a with
  | var idx =>
    dsimp only [argInfo] at hai
    by_cases hlt : (idx : Nat) < nv
    · simp only [hlt, ↓reduceIte] at hai
      obtain ⟨hlvl, hidx_eq⟩ := idx_sub_lt_and_inv hlt
      obtain ⟨t', x₁, x₂, hg1, hg2, hvr, hbr⟩ := henv.entry (nv - 1 - idx) hlvl vi hai
      rw [hidx_eq] at hg1 hg2
      obtain ⟨ht1, hx1⟩ := lookupV_some_of_listGet? hg1 he₁
      subst ht1; subst hx1
      obtain ⟨_, hx2⟩ := lookupV_some_of_listGet? hg2 he₂
      subst hx2
      refine ⟨hvr, fun lvl harg => ?_, hbr⟩
      dsimp only [argLevel?] at harg
      simp only [hlt, ↓reduceIte, Option.some.injEq] at harg
      subst harg
      exact ⟨hlvl, by unfold lookupLvl; rw [hidx_eq]; exact he₁,
        by unfold lookupLvl; rw [hidx_eq]; exact he₂⟩
    · simp only [hlt, ↓reduceIte] at hai; cases hai
  | imm c =>
    dsimp only [evalArg] at he₁ he₂
    cases he₁; cases he₂
    cases t with
    | bits n =>
      dsimp only [argInfo] at hai; cases hai
      exact ⟨⟨rfl, Nat.le_refl _, Nat.le_refl _, by simp⟩,
        (fun _ h => by cases h), (fun h => by cases h)⟩
    | bool =>
      dsimp only [argInfo] at hai; cases hai
      exact ⟨⟨rfl, trivial⟩, (fun _ h => by cases h),
        (fun _ => ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
          (fun _ h => by cases h; rfl)⟩)⟩
    | float _ | pair _ _ =>
      dsimp only [argInfo] at hai; cases hai
      exact ⟨⟨rfl, trivial⟩, (fun _ h => by cases h), (fun h => by cases h)⟩

public theorem checkArgSubtypes_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {ks : List RKind} {v₁ v₂ : Tup Val ts},
      checkArgSubtypes cfg nv env args ks = true →
      evalArgs vs₁ args = some v₁ →
      evalArgs vs₂ args = some v₂ →
      TupValRel cfg ρ₁ ρ₂ ks ts v₁ v₂
  | [], (), [], (), (), _, _, _ => trivial
  | [], (), _ :: _, (), (), hchk, _, _ => by cases hchk
  | _ :: _, (_, _), [], (_, _), (_, _), hchk, _, _ => by cases hchk
  | t :: _, (a, as), k :: ks, (x₁, xs₁), (x₂, xs₂), hchk, he₁, he₂ => by
      dsimp only [checkArgSubtypes] at hchk
      peel1 hchk => vi hai
      simp only [Bool.and_eq_true] at hchk
      dsimp only [evalArgs] at he₁ he₂
      peel1 he₁ => a₁ ha1; peel1 he₁ => as₁ has1
      simp only [Option.some.injEq, Prod.mk.injEq] at he₁
      rcases he₁ with ⟨rfl, rfl⟩
      peel1 he₂ => a₂ ha2; peel1 he₂ => as₂ has2
      simp only [Option.some.injEq, Prod.mk.injEq] at he₂
      rcases he₂ with ⟨rfl, rfl⟩
      have hv := (argInfo_sound henv hai ha1 ha2).1
      exact ⟨ValRel.le_sound hchk.1 hv,
        checkArgSubtypes_sound henv hchk.2 has1 has2⟩

public theorem checkAllScalArgs_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {v₁ v₂ : Tup Val ts},
      checkAllScalArgs nv env args = true →
      evalArgs vs₁ args = some v₁ →
      evalArgs vs₂ args = some v₂ →
      v₁ = v₂
  | [], (), (), (), _, _, _ => rfl
  | t :: _, (a, as), (x₁, xs₁), (x₂, xs₂), hchk, he₁, he₂ => by
      dsimp only [checkAllScalArgs] at hchk
      peel1 hchk => vi hai
      simp only [Bool.and_eq_true] at hchk
      dsimp only [evalArgs] at he₁ he₂
      peel1 he₁ => a₁ ha1; peel1 he₁ => as₁ has1
      simp only [Option.some.injEq, Prod.mk.injEq] at he₁
      rcases he₁ with ⟨rfl, rfl⟩
      peel1 he₂ => a₂ ha2; peel1 he₂ => as₂ has2
      simp only [Option.some.injEq, Prod.mk.injEq] at he₂
      rcases he₂ with ⟨rfl, rfl⟩
      have hv := (argInfo_sound henv hai ha1 ha2).1
      have heq_a : a₁ = a₂ := by
        cases hk : vi.kind <;> rw [hk] at hchk hv <;> simp [RKind.isScal] at hchk
        exact hv.1
      have heq_as := checkAllScalArgs_sound henv hchk.2 has1 has2
      rw [heq_a, heq_as]

public theorem refineKind_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} {ref : BranchRef}
    (href : BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) {t : Ty} {v₁ v₂ : Val t}
    (hl1 : lookupLvl vs₁ nv t ref.lvl = some v₁) (hl2 : lookupLvl vs₂ nv t ref.lvl = some v₂)
    {k : RKind} (hv : ValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    ValRel cfg ρ₁ ρ₂ (refineKind k ref) t v₁ v₂ := by
  cases ref with
  | scalLe _ hi =>
    cases k with
    | scal s =>
      cases s with
      | any =>
        refine ⟨hv.1, ?_⟩; cases t <;> try trivial
        exact ⟨Nat.zero_le _, href.2 _ v₁ v₂ hl1 hl2, Nat.one_dvd _⟩
      | range lo' hi' st =>
        dsimp only [refineKind]
        by_cases hle : lo' ≤ min hi' hi
        · rw [ite_eq_left hle]
          refine ⟨hv.1, ?_⟩; cases t <;> try trivial
          have hhi := href.2 _ v₁ v₂ hl1 hl2
          rcases hv.2 with ⟨hlo, hhi', hdvd⟩
          refine ⟨hlo, Nat.le_min.mpr ⟨hhi', hhi⟩, ?_⟩
          by_cases heq : lo' = min hi' hi
          · rw [heq, beq_self_eq_true, ite_eq_left (rfl : true = true)]
            rw [Nat.sub_eq_zero_of_le (Nat.le_min.mpr ⟨hhi', hhi⟩)]; exact Nat.dvd_refl 0
          · rw [ite_eq_right (fun hc => absurd (beq_iff_eq.mp hc) heq)]
            exact hdvd
        · rw [ite_eq_right hle]; exact hv
      | _ => exact hv
    | _ => exact hv
  | scalGe _ lo =>
    cases k with
    | scal s =>
      cases s with
      | range lo' hi' st =>
        dsimp only [refineKind]
        by_cases hle : max lo' lo ≤ hi'
        · rw [ite_eq_left hle]
          refine ⟨hv.1, ?_⟩; cases t <;> try trivial
          have hlo := href.2 _ v₁ v₂ hl1 hl2
          rcases hv.2 with ⟨hlo', hhi, hdvd⟩
          refine ⟨Nat.max_le.mpr ⟨hlo', hlo⟩, hhi, ?_⟩
          by_cases heq : max lo' lo = hi'
          · rw [heq, beq_self_eq_true, ite_eq_left (rfl : true = true)]
            rw [Nat.sub_eq_zero_of_le hhi]; exact Nat.dvd_refl 0
          · rw [ite_eq_right (fun hc => absurd (beq_iff_eq.mp hc) heq)]
            by_cases hle' : lo ≤ lo'
            · rw [ite_eq_left hle', Nat.max_eq_left hle']; exact hdvd
            · rw [ite_eq_right hle']; exact Nat.one_dvd _
        · rw [ite_eq_right hle]; exact hv
      | regCap _ _ | totalCap _ | baseCap _ _ =>
        rcases hv with ⟨rfl, hsv⟩
        refine ⟨rfl, ?_⟩
        cases t with
        | bits n =>
          by_cases hn : n = 64
          · subst hn
            have hlo := href.2 64 v₁ v₁ hl1 hl2
            delta ScalRel ScalRel.match_1 ScalRel._sparseCasesOn_1 at hsv ⊢
            dsimp only at hsv ⊢; simp only [↓reduceDIte] at hsv ⊢
            first
            | exact ⟨hsv.1, Nat.max_le.mpr ⟨hsv.2.1, hlo⟩, hsv.2.2⟩
            | exact ⟨Nat.max_le.mpr ⟨hsv.1, hlo⟩, hsv.2⟩
          · delta ScalRel ScalRel.match_1 ScalRel._sparseCasesOn_1 at ⊢
            dsimp only at ⊢; simp only [hn, ↓reduceDIte]
        | _ => trivial
      | _ => exact hv
    | _ => exact hv
  | ptrNonNull _ r bnd =>
    cases k <;> try exact hv
    dsimp only [refineKind]
    split <;> try exact hv
    next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, rfl⟩
      obtain rfl := valRel_bits64_of_nonScal rfl hv
      exact href.2.2 v₁ v₂ hl1 hl2 hv
  | hdrNonNull _ r off =>
    cases k <;> try exact hv
    dsimp only [refineKind]
    split <;> try exact hv
    next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, rfl⟩
      obtain rfl := valRel_bits64_of_nonScal rfl hv
      exact href.2.2 v₁ v₂ hl1 hl2 hv
  | ptrStrictInReg _ r =>
    cases k <;> try exact hv
    dsimp only [refineKind]
    split <;> try exact hv
    next hcond =>
      simp only [beq_iff_eq] at hcond
      subst hcond
      obtain rfl := valRel_bits64_of_nonScal rfl hv
      exact href.2.2 v₁ v₂ hl1 hl2 ⟨_, hv⟩
  | ptrGeLo _ r lo =>
    cases k <;> try exact hv
    cases ‹PtrBnd› <;> try exact hv
    dsimp only [refineKind]
    split <;> try exact hv
    next hcond =>
      simp only [beq_iff_eq] at hcond
      subst hcond
      obtain rfl := valRel_bits64_of_nonScal rfl hv
      exact href.2.2 v₁ v₂ hl1 hl2 _ _ hv
  | codePtrNonNull _ as bs aks rks =>
    cases k <;> try exact hv
    dsimp only [refineKind]
    split <;> try exact hv
    next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨rfl, rfl⟩, hak⟩, hrk⟩
      obtain rfl := RKind.listEq_of_beq _ _ hak
      obtain rfl := RKind.listEq_of_beq _ _ hrk
      obtain rfl := valRel_bits64_of_nonScal rfl hv
      exact href.2 v₁ v₂ hl1 hl2 hv

public theorem RelocEnvRel.refineBranchRef {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {ref : BranchRef}
    (href : BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) :
    RelocEnvRel cfg ρ₁ ρ₂ nv (applyBranchRef env ref) vs₁ vs₂ := by
  unfold applyBranchRef; dsimp only
  cases hf : env.find? ref.lvl with
  | none => exact henv
  | some vi0 =>
    refine ⟨henv.len₁, henv.len₂, fun lvl hlvl vi hfind => ?_⟩
    rw [Trie.find?_insert] at hfind
    by_cases heq : lvl = ref.lvl
    · subst lvl
      simp only [↓reduceIte, Option.some.injEq] at hfind
      subst hfind
      obtain ⟨t, v₁, v₂, hg1, hg2, hvr, hbr⟩ := henv.entry ref.lvl hlvl vi0 hf
      refine ⟨t, v₁, v₂, hg1, hg2, ?_, hbr⟩
      exact refineKind_sound href (lookupV_of_listGet? hg1) (lookupV_of_listGet? hg2) hvr
    · simp only [heq, ↓reduceIte] at hfind
      exact henv.entry lvl hlvl vi hfind

public theorem RelocEnvRel.refineBranchRefs {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} :
    ∀ {env : Trie VarInfo} {refs : List BranchRef},
      RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      (∀ ref ∈ refs, BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) →
      RelocEnvRel cfg ρ₁ ρ₂ nv (applyBranchRefs env refs) vs₁ vs₂
  | _, [], henv, _ => henv
  | env, ref :: refs, henv, hall =>
      RelocEnvRel.refineBranchRefs (env := applyBranchRef env ref) (refs := refs)
        (henv.refineBranchRef (hall ref List.mem_cons_self))
        (fun r hr => hall r (List.mem_cons_of_mem _ hr))

public theorem RelocEnvRel.refineAddrRef {cfg : RelocCfg} {ρ₁ ρ₂ : Placement} {nv : Nat}
    {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) {a : Arg K i64} {a₁ a₂ : BitVec 64}
    {refK? : Option RKind}
    (ha1 : evalArg vs₁ a = some a₁) (ha2 : evalArg vs₂ a = some a₂)
    (href : ∀ rk, refK? = some rk → ValRel cfg ρ₁ ρ₂ rk i64 a₁ a₂) :
    RelocEnvRel cfg ρ₁ ρ₂ nv (applyAddrRef env (argLevel? nv a) refK?) vs₁ vs₂ := by
  unfold applyAddrRef
  cases hl : argLevel? nv a with
  | none => exact henv
  | some lvl =>
    cases refK? with
    | none => exact henv
    | some rk =>
      dsimp only
      cases hf : env.find? lvl with
      | none => exact henv
      | some vi0 =>
        refine ⟨henv.len₁, henv.len₂, fun l hl_lt vi hfind => ?_⟩
        rw [Trie.find?_insert] at hfind
        by_cases heq : l = lvl
        · subst heq
          simp only [↓reduceIte, Option.some.injEq] at hfind
          subst hfind
          obtain ⟨t, v₁, v₂, hg1, hg2, _, hbr⟩ := henv.entry l hl_lt vi0 hf
          cases a with
          | imm _ => cases hl
          | var idx =>
            dsimp only [argLevel?] at hl
            split at hl
            · next hidx_lt =>
              simp only [Option.some.injEq] at hl
              have hidx_eq : nv - 1 - l = idx :=
                hl ▸ Nat.sub_sub_self (Nat.le_sub_one_of_lt hidx_lt)
              rw [hidx_eq] at hg1 hg2
              obtain ⟨ht1, hv1⟩ := lookupV_some_of_listGet? hg1 ha1
              subst ht1
              obtain ⟨_, hv2⟩ := lookupV_some_of_listGet? hg2 ha2
              dsimp only at hv1 hv2
              rw [hv1] at hg1; rw [hv2] at hg2
              exact ⟨i64, a₁, a₂, by rw [hidx_eq]; exact hg1, by rw [hidx_eq]; exact hg2,
                href rk rfl, fun h => by cases h⟩
            · cases hl
        · simp only [heq, ↓reduceIte] at hfind
          exact henv.entry l hl_lt vi hfind

/-! ## 3. BitVec, Divisibility, and Ext-4 Alignment-Mask Helpers -/

private theorem findMaskLog2Aux_sound {m : Nat} (aux : Nat → Nat → Option Nat) (target : Nat → Nat)
    (h0 : ∀ base, aux 0 base = none)
    (hstep : ∀ f base, aux (f + 1) base =
      if (m == target base) = true then some base else aux f (base + 1))
    {maxK k : Nat} (h : aux (maxK + 1) 0 = some k) :
    k ≤ maxK ∧ m = target k := by
  have go : ∀ fuel base, aux fuel base = some k →
      base ≤ k ∧ k < base + fuel ∧ m = target k := by
    intro fuel
    induction fuel with
    | zero => intro base hb; rw [h0] at hb; cases hb
    | succ f ih =>
      intro base hf
      rw [hstep] at hf
      by_cases hhit : m = target base
      · rw [hhit, beq_self_eq_true, ite_eq_left (rfl : true = true)] at hf
        cases hf; exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.zero_lt_succ f), hhit⟩
      · rw [ite_eq_right (fun hc => absurd (beq_iff_eq.mp hc) hhit)] at hf
        obtain ⟨h1, h2, h3⟩ := ih (base + 1) hf
        exact ⟨Nat.le_trans (Nat.le_succ base) h1,
          (Nat.add_right_comm base 1 f).trans (Nat.add_assoc base f 1) ▸ h2, h3⟩
  obtain ⟨_, hlt, heq⟩ := go (maxK + 1) 0 h
  rw [Nat.zero_add] at hlt
  exact ⟨Nat.le_of_lt_succ hlt, heq⟩

public theorem findLowMaskLog2_sound {m maxK k : Nat} (h : findLowMaskLog2 m maxK = some k) :
    k ≤ maxK ∧ m = 2 ^ k - 1 :=
  findMaskLog2Aux_sound (findLowMaskLog2Aux m) (fun b => 2 ^ b - 1)
    (fun _ => rfl) (fun _ _ => rfl) h

public theorem findHighAlignLog2_sound {m maxK k : Nat} (h : findHighAlignLog2 m maxK = some k) :
    k ≤ maxK ∧ m = u64MaxNat - (2 ^ k - 1) :=
  findMaskLog2Aux_sound (findHighAlignLog2Aux m) (fun b => u64MaxNat - (2 ^ b - 1))
    (fun _ => rfl) (fun _ _ => rfl) h

private theorem two_pow_sub_one_lt_u64 {k : Nat} (hk : k ≤ 64) : 2 ^ k - 1 < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (Nat.zero_lt_succ 1)) (Nat.zero_lt_succ 0))
    (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hk)

public theorem bv64_toNat_and_lowMask (x : BitVec 64) {k : Nat} (hk : k ≤ 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hlt := two_pow_sub_one_lt_u64 hk
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem bv64_and_lowMask_add_dvd (x d : BitVec 64) {k : Nat} (hk : k ≤ 64)
    (hdvd : 2 ^ k ∣ d.toNat) :
    (x + d) &&& BitVec.ofNat 64 (2 ^ k - 1) = x &&& BitVec.ofNat 64 (2 ^ k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_toNat_and_lowMask _ hk, bv64_toNat_and_lowMask _ hk, BitVec.toNat_add]
  have hdvd64 : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  rw [Nat.mod_mod_of_dvd _ hdvd64]
  rcases hdvd with ⟨q, hq⟩
  rw [hq, Nat.add_mul_mod_self_left]

private theorem bv64_and_highAlign_add_lowMask (x : BitVec 64) {k : Nat} (hk : k ≤ 64) :
    (x &&& BitVec.ofNat 64 (u64MaxNat - (2 ^ k - 1))) +
      (x &&& BitVec.ofNat 64 (2 ^ k - 1)) = x := by
  have hlow_lt := two_pow_sub_one_lt_u64 hk
  have hhi_eq : BitVec.ofNat 64 (u64MaxNat - (2 ^ k - 1)) = ~~~(BitVec.ofNat 64 (2 ^ k - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlow_lt]
    have hm : u64MaxNat = 2 ^ 64 - 1 := rfl
    have hhi_lt : 2 ^ 64 - 1 - (2 ^ k - 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (Nat.pow_pos (Nat.zero_lt_succ 1)) (Nat.zero_lt_succ 0))
    rw [hm, Nat.mod_eq_of_lt hhi_lt]
  rw [hhi_eq]
  have hdisj : (x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))) &&&
      (x &&& BitVec.ofNat 64 (2 ^ k - 1)) = 0#64 := by bv_bit_grind
  have hor : (x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))) |||
      (x &&& BitVec.ofNat 64 (2 ^ k - 1)) = x := by bv_bit_grind
  exact (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).trans hor

public theorem bv64_and_highAlign_eq_sub_lowMask (x : BitVec 64) {k : Nat} (hk : k ≤ 64) :
    x &&& BitVec.ofNat 64 (u64MaxNat - (2 ^ k - 1)) =
      x - (x &&& BitVec.ofNat 64 (2 ^ k - 1)) := by
  have h := bv64_and_highAlign_add_lowMask x hk
  calc x &&& BitVec.ofNat 64 (u64MaxNat - (2 ^ k - 1))
      = (x &&& BitVec.ofNat 64 (u64MaxNat - (2 ^ k - 1))) +
          (x &&& BitVec.ofNat 64 (2 ^ k - 1)) -
          (x &&& BitVec.ofNat 64 (2 ^ k - 1)) := (BitVec.add_sub_cancel _ _).symm
    _ = x - (x &&& BitVec.ofNat 64 (2 ^ k - 1)) := by rw [h]

public theorem bv64_and_highAlign_add_dvd (x d : BitVec 64) {k : Nat} (hk : k ≤ 64)
    (hdvd : 2 ^ k ∣ d.toNat) :
    (x + d) &&& BitVec.ofNat 64 (u64MaxNat - (2 ^ k - 1)) =
      (x &&& BitVec.ofNat 64 (u64MaxNat - (2 ^ k - 1))) + d := by
  rw [bv64_and_highAlign_eq_sub_lowMask (x + d) hk,
    bv64_and_highAlign_eq_sub_lowMask x hk,
    bv64_and_lowMask_add_dvd x d hk hdvd]
  simp only [BitVec.sub_eq_add_neg]; ac_rfl

public theorem sub_mod_mono {a b p : Nat} (hab : a ≤ b) :
    a - a % p ≤ b - b % p := by
  have ha : a - a % p = p * (a / p) := Nat.sub_eq_of_eq_add (Nat.div_add_mod a p).symm
  have hb : b - b % p = p * (b / p) := Nat.sub_eq_of_eq_add (Nat.div_add_mod b p).symm
  rw [ha, hb]
  exact Nat.mul_le_mul_left p (Nat.div_le_div_right hab)


end LeanQbe.T
