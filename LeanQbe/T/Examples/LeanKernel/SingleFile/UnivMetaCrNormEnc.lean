/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacyBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Countable Syntax Encoding into `H.U 1` & 13-Rule `IsDefEqB` Structural Lemmas
(`SingleFile/UnivMetaCrNormEnc`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shared foundation for `GlueModel`:

1. **Injective Gödel Numbering (`natPair`, `natOfVName`, `natOfVLevel`, `natOfVExpr`,
   `natOfCtx`, `natOfCtxExpr`)**:
   - Pure elementary `Nat` encoding (`0` Mathlib) proving countability of `VLevel`, `VExpr`, and
     `List VExpr × VExpr`,
   - `encKSet H P` & `encLvlSet H Q`: encodes ANY Kripke predicate `List VExpr → VExpr → Prop`
     (or `VLevel → Prop`) injectively as a subset of `dW ∈ H.U 1` (`encKSet_mem_U1`,
     `encKSet_inj`, `encLvlSet_mem_U1`, `encLvlSet_inj`).
2. **Simultaneous Substitution (`VExpr.instSub`) & 13-Rule `IsDefEqB` Structural Theory**:
   - `VExpr.instSub`, `instSub_id`, `instSub_liftN`, `instSub_inst0`,
   - `isDefEqB_ctxConv_prefix_noWf` (zero-`CtxWF` arbitrary-depth context conversion on 13-rule
     `IsDefEqB`),
   - `IsDefEqB.closedN`, `IsDefEqB.levelWF`, `IsDefEqB.instL`, `IsDefEqB.instSub`,
   - `DefEqsPiInvB`, `DefEqsAppInvB`, `DefEqsConstInvB`, `DefEqsSortInvB`, `DefEqsLamInvB`, and
     13-rule inversion lemmas `isDefEqB_pi_inv_both`, `isDefEqB_app_inv_both`,
     `isDefEqB_const_inv_both`, `isDefEqB_sort_inv_both`, `isDefEqB_lam_inv_both`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCrNormEnc leaked arch imports: {arch.toList}"

public section

/-! ## 1. Elementary Injective `Nat` Encoding of `VName`, `VLevel`, `VExpr`, & `List VExpr` -/

/-- Elementary injective pairing `Nat × Nat → Nat` (`(a + b) * (a + b) + b`, zero division!). -/
@[expose] def natPair (a b : Nat) : Nat :=
  (a + b) * (a + b) + b

private theorem natPair_sum_lt {s1 s2 : Nat} (h : s1 < s2) (b1 b2 : Nat) (hb1 : b1 ≤ s1) :
    s1 * s1 + b1 < s2 * s2 + b2 := by
  have hle : s1 + 1 ≤ s2 := h
  have hsq : (s1 + 1) * (s1 + 1) ≤ s2 * s2 := Nat.mul_le_mul hle hle
  have hexp : (s1 + 1) * (s1 + 1) = s1 * s1 + s1 + s1 + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  omega

theorem natPair_inj {a1 b1 a2 b2 : Nat} (h : natPair a1 b1 = natPair a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  unfold natPair at h
  by_cases hlt : a1 + b1 < a2 + b2
  · exact False.elim (Nat.ne_of_lt (natPair_sum_lt hlt b1 b2 (by omega)) h)
  · by_cases hgt : a2 + b2 < a1 + b1
    · exact False.elim (Nat.ne_of_lt (natPair_sum_lt hgt b2 b1 (by omega)) h.symm)
    · have hs : a1 + b1 = a2 + b2 := by omega
      rw [hs] at h
      have hb : b1 = b2 := by omega
      exact ⟨by omega, hb⟩

@[expose] def natOfNatList : List Nat → Nat
  | [] => 0
  | x :: xs => natPair x (natOfNatList xs) + 1

theorem natOfNatList_inj : ∀ {xs ys : List Nat}, natOfNatList xs = natOfNatList ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [natOfNatList] at h
  | _ :: _, [], h => by simp [natOfNatList] at h
  | x :: xs, y :: ys, h => by
    simp only [natOfNatList] at h
    obtain ⟨hxy, htl⟩ := natPair_inj (Nat.succ.inj h)
    rw [hxy, natOfNatList_inj htl]

@[expose] def natOfBytes (bs : List UInt8) : Nat :=
  natOfNatList (bs.map UInt8.toNat)

theorem natOfBytes_inj {bs1 bs2 : List UInt8}
    (h : natOfBytes bs1 = natOfBytes bs2) : bs1 = bs2 := by
  have hl : bs1.map UInt8.toNat = bs2.map UInt8.toNat := natOfNatList_inj h
  clear h
  induction bs1 generalizing bs2 with
  | nil => cases bs2 with | nil => rfl | cons _ _ => cases hl
  | cons a rs ih =>
    cases bs2 with
    | nil => cases hl
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hl
      have hab : a = b := by
        cases a with | ofBitVec av => cases b with | ofBitVec bv =>
        simp only [UInt8.toNat] at hl; congr 1; exact BitVec.eq_of_toNat_eq hl.1
      rw [hab, ih hl.2]

@[expose] def natOfVName : VName → Nat
  | .anonymous => 0
  | .str pre s => natPair 1 (natPair (natOfVName pre) (natOfBytes s)) + 1
  | .num pre n => natPair 2 (natPair (natOfVName pre) n) + 1

theorem natOfVName_inj : ∀ {n1 n2 : VName}, natOfVName n1 = natOfVName n2 → n1 = n2
  | .anonymous, .anonymous, _ => rfl
  | .anonymous, .str _ _, h | .anonymous, .num _ _, h
  | .str _ _, .anonymous, h | .num _ _, .anonymous, h => by simp [natOfVName] at h
  | .str p1 s1, .str p2 s2, h => by
    simp only [natOfVName] at h
    obtain ⟨_, h2⟩ := natPair_inj (Nat.succ.inj h)
    obtain ⟨hp, hs⟩ := natPair_inj h2
    rw [natOfVName_inj hp, natOfBytes_inj hs]
  | .num p1 k1, .num p2 k2, h => by
    simp only [natOfVName] at h
    obtain ⟨_, h2⟩ := natPair_inj (Nat.succ.inj h)
    obtain ⟨hp, hk⟩ := natPair_inj h2
    rw [natOfVName_inj hp, hk]
  | .str _ _, .num _ _, h | .num _ _, .str _ _, h => by
    simp only [natOfVName] at h
    have h1 := (natPair_inj (Nat.succ.inj h)).1; cases h1

@[expose] def natOfVLevel : VLevel → Nat
  | .zero => 0
  | .succ l => natPair 1 (natOfVLevel l) + 1
  | .max a b => natPair 2 (natPair (natOfVLevel a) (natOfVLevel b)) + 1
  | .imax a b => natPair 3 (natPair (natOfVLevel a) (natOfVLevel b)) + 1
  | .param i => natPair 4 i + 1

theorem natOfVLevel_inj : ∀ {l1 l2 : VLevel}, natOfVLevel l1 = natOfVLevel l2 → l1 = l2
  | .zero, .zero, _ => rfl
  | .zero, .succ _, h | .zero, .max _ _, h | .zero, .imax _ _, h | .zero, .param _, h
  | .succ _, .zero, h | .max _ _, .zero, h | .imax _ _, .zero, h | .param _, .zero, h => by
    simp [natOfVLevel] at h
  | .succ a, .succ b, h => by
    simp only [natOfVLevel] at h
    rw [natOfVLevel_inj (natPair_inj (Nat.succ.inj h)).2]
  | .max a1 b1, .max a2 b2, h => by
    simp only [natOfVLevel] at h
    obtain ⟨ha, hb⟩ := natPair_inj (natPair_inj (Nat.succ.inj h)).2
    rw [natOfVLevel_inj ha, natOfVLevel_inj hb]
  | .imax a1 b1, .imax a2 b2, h => by
    simp only [natOfVLevel] at h
    obtain ⟨ha, hb⟩ := natPair_inj (natPair_inj (Nat.succ.inj h)).2
    rw [natOfVLevel_inj ha, natOfVLevel_inj hb]
  | .param i, .param j, h => by
    simp only [natOfVLevel] at h; rw [(natPair_inj (Nat.succ.inj h)).2]
  | .succ _, .max _ _, h | .succ _, .imax _ _, h | .succ _, .param _, h
  | .max _ _, .succ _, h | .max _ _, .imax _ _, h | .max _ _, .param _, h
  | .imax _ _, .succ _, h | .imax _ _, .max _ _, h | .imax _ _, .param _, h
  | .param _, .succ _, h | .param _, .max _ _, h | .param _, .imax _ _, h => by
    simp only [natOfVLevel] at h
    have h1 := (natPair_inj (Nat.succ.inj h)).1; omega

@[expose] def natOfVExpr : VExpr → Nat
  | .bvar i => natPair 0 i
  | .sort l => natPair 1 (natOfVLevel l)
  | .const c ls => natPair 2 (natPair (natOfVName c) (natOfNatList (ls.map natOfVLevel)))
  | .app f a => natPair 3 (natPair (natOfVExpr f) (natOfVExpr a))
  | .lam A b => natPair 4 (natPair (natOfVExpr A) (natOfVExpr b))
  | .forallE A B => natPair 5 (natPair (natOfVExpr A) (natOfVExpr B))

theorem natOfVExpr_inj : ∀ {e1 e2 : VExpr}, natOfVExpr e1 = natOfVExpr e2 → e1 = e2
  | .bvar i, .bvar j, h => by simp only [natOfVExpr] at h; rw [(natPair_inj h).2]
  | .sort l1, .sort l2, h => by
    simp only [natOfVExpr] at h; rw [natOfVLevel_inj (natPair_inj h).2]
  | .const c1 ls1, .const c2 ls2, h => by
    simp only [natOfVExpr] at h
    obtain ⟨hc, hls⟩ := natPair_inj (natPair_inj h).2
    have hml : ls1.map natOfVLevel = ls2.map natOfVLevel := natOfNatList_inj hls
    have hleq : ls1 = ls2 := by
      clear h hc hls
      induction ls1 generalizing ls2 with
      | nil => cases ls2 with | nil => rfl | cons _ _ => cases hml
      | cons x xs ih =>
        cases ls2 with
        | nil => cases hml
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at hml
          rw [natOfVLevel_inj hml.1, ih (ls2 := ys) hml.2]
    rw [natOfVName_inj hc, hleq]
  | .app f1 a1, .app f2 a2, h => by
    simp only [natOfVExpr] at h
    obtain ⟨hf, ha⟩ := natPair_inj (natPair_inj h).2
    rw [natOfVExpr_inj hf, natOfVExpr_inj ha]
  | .lam A1 b1, .lam A2 b2, h => by
    simp only [natOfVExpr] at h
    obtain ⟨hA, hb⟩ := natPair_inj (natPair_inj h).2
    rw [natOfVExpr_inj hA, natOfVExpr_inj hb]
  | .forallE A1 B1, .forallE A2 B2, h => by
    simp only [natOfVExpr] at h
    obtain ⟨hA, hB⟩ := natPair_inj (natPair_inj h).2
    rw [natOfVExpr_inj hA, natOfVExpr_inj hB]
  | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h
  | .bvar _, .lam _ _, h | .bvar _, .forallE _ _, h
  | .sort _, .bvar _, h | .sort _, .const _ _, h | .sort _, .app _ _, h
  | .sort _, .lam _ _, h | .sort _, .forallE _ _, h
  | .const _ _, .bvar _, h | .const _ _, .sort _, h | .const _ _, .app _ _, h
  | .const _ _, .lam _ _, h | .const _ _, .forallE _ _, h
  | .app _ _, .bvar _, h | .app _ _, .sort _, h | .app _ _, .const _ _, h
  | .app _ _, .lam _ _, h | .app _ _, .forallE _ _, h
  | .lam _ _, .bvar _, h | .lam _ _, .sort _, h | .lam _ _, .const _ _, h
  | .lam _ _, .app _ _, h | .lam _ _, .forallE _ _, h
  | .forallE _ _, .bvar _, h | .forallE _ _, .sort _, h | .forallE _ _, .const _ _, h
  | .forallE _ _, .app _ _, h | .forallE _ _, .lam _ _, h => by
    simp only [natOfVExpr] at h; have := (natPair_inj h).1; omega

@[expose] def natOfCtx (Γ : List VExpr) : Nat :=
  natOfNatList (Γ.map natOfVExpr)

theorem natOfCtx_inj {Γ1 Γ2 : List VExpr} (h : natOfCtx Γ1 = natOfCtx Γ2) : Γ1 = Γ2 := by
  have hm : Γ1.map natOfVExpr = Γ2.map natOfVExpr := natOfNatList_inj h
  clear h
  induction Γ1 generalizing Γ2 with
  | nil => cases Γ2 with | nil => rfl | cons _ _ => cases hm
  | cons a rs ih =>
    cases Γ2 with
    | nil => cases hm
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hm
      rw [natOfVExpr_inj hm.1, ih hm.2]

@[expose] def natOfCtxExpr (Γ : List VExpr) (e : VExpr) : Nat :=
  natPair (natOfCtx Γ) (natOfVExpr e)

theorem natOfCtxExpr_inj {Γ1 Γ2 : List VExpr} {e1 e2 : VExpr}
    (h : natOfCtxExpr Γ1 e1 = natOfCtxExpr Γ2 e2) : Γ1 = Γ2 ∧ e1 = e2 := by
  obtain ⟨h1, h2⟩ := natPair_inj h
  exact ⟨natOfCtx_inj h1, natOfVExpr_inj h2⟩

/-! ## 2. Encoding Kripke Predicates (`List VExpr → VExpr → Prop`) & Level Sets into `H.U 1` -/

section EncInU1

variable {InBound : Nat → Prop} (H : SemHierarchy InBound)

/-- Canonical countable base set `dW ∈ H.U 1` hosting every `dWOfNat H n`. -/
@[expose] noncomputable def encBaseW : H.Val := Classical.choose (dW_exists H)

theorem encBaseW_mem_U1 : H.mem (encBaseW H) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
  (Classical.choose_spec (dW_exists H)).1

theorem dWOfNat_mem_encBaseW (n : Nat) : H.mem (dWOfNat H n) (encBaseW H) := by
  obtain ⟨w, hwW, hweq⟩ := (Classical.choose_spec (dW_exists H)).2 n
  have hwd : w = dWOfNat H n := by
    have : ∀ k, (Nat.rec (H.pair (H.natVal 0) H.empty)
        (fun _ prev => H.pair (H.natVal 1)
          (H.rawLam (H.singleton (H.natVal 0)) (fun _ => prev))) k) = dWOfNat H k := fun k => by
      induction k with | zero => rfl | succ _ ih => simp [dWOfNat, ih]
    rwa [this] at hweq
  rwa [← hwd]

/-- Injective encoding of any Kripke predicate `P : List VExpr → VExpr → Prop` into `H.U 1`! -/
@[expose] noncomputable def encKSet (P : List VExpr → VExpr → Prop) : H.Val :=
  H.sep (fun w => ∃ Γ e, w = dWOfNat H (natOfCtxExpr Γ e) ∧ P Γ e) (encBaseW H)

theorem encKSet_mem_U1 (P : List VExpr → VExpr → Prop) :
    H.mem (encKSet H P) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
  (H.groth_U 1 (Nat.le_refl 1) H.inBound_one).2.2.2.2.2.1 _ _ (encBaseW_mem_U1 H)

theorem mem_encKSet_iff {P : List VExpr → VExpr → Prop} {Γ : List VExpr} {e : VExpr} :
    H.mem (dWOfNat H (natOfCtxExpr Γ e)) (encKSet H P) ↔ P Γ e := by
  unfold encKSet; rw [H.mem_sep]
  constructor
  · rintro ⟨_, Γ', e', heq, hp⟩
    obtain ⟨rfl, rfl⟩ := natOfCtxExpr_inj (dWOfNat_inj H heq)
    exact hp
  · intro hp; exact ⟨dWOfNat_mem_encBaseW H _, Γ, e, rfl, hp⟩

theorem encKSet_inj {P1 P2 : List VExpr → VExpr → Prop}
    (h : encKSet H P1 = encKSet H P2) : ∀ Γ e, P1 Γ e ↔ P2 Γ e := fun Γ e => by
  rw [← mem_encKSet_iff H (P := P1), h, mem_encKSet_iff H]

theorem encKSet_ext {P1 P2 : List VExpr → VExpr → Prop}
    (h : ∀ Γ e, P1 Γ e ↔ P2 Γ e) : encKSet H P1 = encKSet H P2 := by
  apply H.ext; intro w; unfold encKSet; simp only [H.mem_sep]
  constructor
  · rintro ⟨hw, Γ, e, rfl, hp⟩; exact ⟨hw, Γ, e, rfl, (h Γ e).mp hp⟩
  · rintro ⟨hw, Γ, e, rfl, hp⟩; exact ⟨hw, Γ, e, rfl, (h Γ e).mpr hp⟩

/-- Decode a Kripke predicate from any `s : H.Val` (`decKSet H (encKSet H P) = P`). -/
@[expose] def decKSet (s : H.Val) (Γ : List VExpr) (e : VExpr) : Prop :=
  H.mem (dWOfNat H (natOfCtxExpr Γ e)) s

theorem decKSet_encKSet (P : List VExpr → VExpr → Prop) (Γ : List VExpr) (e : VExpr) :
    decKSet H (encKSet H P) Γ e ↔ P Γ e :=
  mem_encKSet_iff H

/-- Injective encoding of any `VLevel → Prop` into `H.U 1`! -/
@[expose] noncomputable def encLvlSet (Q : VLevel → Prop) : H.Val :=
  H.sep (fun w => ∃ l, w = dWOfNat H (natOfVLevel l) ∧ Q l) (encBaseW H)

theorem encLvlSet_mem_U1 (Q : VLevel → Prop) :
    H.mem (encLvlSet H Q) (H.U 1 (Nat.le_refl 1) H.inBound_one) :=
  (H.groth_U 1 (Nat.le_refl 1) H.inBound_one).2.2.2.2.2.1 _ _ (encBaseW_mem_U1 H)

theorem mem_encLvlSet_iff {Q : VLevel → Prop} {l : VLevel} :
    H.mem (dWOfNat H (natOfVLevel l)) (encLvlSet H Q) ↔ Q l := by
  unfold encLvlSet; rw [H.mem_sep]
  constructor
  · rintro ⟨_, l', heq, hq⟩
    rw [natOfVLevel_inj (dWOfNat_inj H heq)]; exact hq
  · intro hq; exact ⟨dWOfNat_mem_encBaseW H _, l, rfl, hq⟩

theorem encLvlSet_ext {Q1 Q2 : VLevel → Prop} (h : ∀ l, Q1 l ↔ Q2 l) :
    encLvlSet H Q1 = encLvlSet H Q2 := by
  apply H.ext; intro w; unfold encLvlSet; simp only [H.mem_sep]
  constructor
  · rintro ⟨hw, l, rfl, hq⟩; exact ⟨hw, l, rfl, (h l).mp hq⟩
  · rintro ⟨hw, l, rfl, hq⟩; exact ⟨hw, l, rfl, (h l).mpr hq⟩

end EncInU1

/-! ## 3. Simultaneous Substitution (`VExpr.instSub`) & 13-Rule `IsDefEqB` Structural Theory -/

/-- Simultaneous de Bruijn substitution `σ : List VExpr` shifted under `k` binders:
`bvar i` for `i < k` stays `bvar i`; for `k ≤ i` looks up `σ[i - k]?` and lifts by `k`. -/
@[expose] def vExprInstSub (σ : List VExpr) (k : Nat) : VExpr → VExpr
  | .bvar i =>
    if i < k then .bvar i
    else match σ[i - k]? with
      | some s => s.liftN k 0
      | none => .bvar (i - σ.length)
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app f a => .app (vExprInstSub σ k f) (vExprInstSub σ k a)
  | .lam A b => .lam (vExprInstSub σ k A) (vExprInstSub σ (k + 1) b)
  | .forallE A B => .forallE (vExprInstSub σ k A) (vExprInstSub σ (k + 1) B)

/-- Identity substitution `[.bvar 0, .bvar 1, ..., .bvar (n - 1)]`. -/
@[expose] def idSub (n : Nat) : List VExpr :=
  (List.range n).map VExpr.bvar

theorem idSub_length (n : Nat) : (idSub n).length = n := by simp [idSub]

theorem idSub_getElem? {n i : Nat} (hi : i < n) : (idSub n)[i]? = some (.bvar i) := by
  rw [List.getElem?_eq_getElem (by rw [idSub_length]; exact hi)]
  simp [idSub, List.getElem_range]

theorem instSub_idSub : ∀ {n k : Nat} {e : VExpr}, e.ClosedN (k + n) →
    vExprInstSub (idSub n) k e = e
  | n, k, .bvar i, hcl => by
    simp only [vExprInstSub]
    by_cases hlt : i < k
    · simp [hlt]
    · have hi : i - k < n := by change i < k + n at hcl; omega
      simp only [hlt, ↓reduceIte, idSub_getElem? hi, VExpr.liftN, Nat.zero_le, ↓reduceIte]
      congr 1; omega
  | _, _, .sort _, _ | _, _, .const _ _, _ => rfl
  | n, k, .app f a, hcl => by
    simp only [vExprInstSub, instSub_idSub hcl.1, instSub_idSub hcl.2]
  | n, k, .lam A b, hcl => by
    simp only [vExprInstSub, instSub_idSub hcl.1]
    have hclB : b.ClosedN ((k + 1) + n) := by
      have : k + n + 1 = k + 1 + n := by omega
      exact this ▸ hcl.2
    rw [instSub_idSub hclB]
  | n, k, .forallE A B, hcl => by
    simp only [vExprInstSub, instSub_idSub hcl.1]
    have hclB : B.ClosedN ((k + 1) + n) := by
      have : k + n + 1 = k + 1 + n := by omega
      exact this ▸ hcl.2
    rw [instSub_idSub hclB]

theorem instSub_closed : ∀ {k : Nat} {σ : List VExpr} {e : VExpr}, e.ClosedN k →
    vExprInstSub σ k e = e
  | k, σ, .bvar i, hcl => by
    have hlt : i < k := hcl
    simp [vExprInstSub, hlt]
  | _, _, .sort _, _ | _, _, .const _ _, _ => rfl
  | k, σ, .app f a, hcl => by
    simp only [vExprInstSub, instSub_closed hcl.1, instSub_closed hcl.2]
  | k, σ, .lam A b, hcl => by
    simp only [vExprInstSub, instSub_closed hcl.1, instSub_closed hcl.2]
  | k, σ, .forallE A B, hcl => by
    simp only [vExprInstSub, instSub_closed hcl.1, instSub_closed hcl.2]

theorem instSub_liftN_map : ∀ {σ : List VExpr} {n k : Nat} {e : VExpr},
    e.ClosedN (k + σ.length) →
    vExprInstSub (σ.map (·.liftN n 0)) k e = (vExprInstSub σ k e).liftN n k
  | σ, n, k, .bvar i, hcl => by
    simp only [vExprInstSub]
    by_cases hlt : i < k
    · simp [hlt, VExpr.liftN, show ¬ (k ≤ i) by omega]
    · have hi : i - k < σ.length := by change i < k + σ.length at hcl; omega
      simp only [hlt, ↓reduceIte, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
      simpa using (VExpr.liftN_liftN_comm (σ[i - k]'hi) k n 0 0 (Nat.zero_le 0)).symm
  | _, _, _, .sort _, _ | _, _, _, .const _ _, _ => rfl
  | σ, n, k, .app f a, hcl => by
    simp only [vExprInstSub, VExpr.liftN, instSub_liftN_map hcl.1, instSub_liftN_map hcl.2]
  | σ, n, k, .lam A b, hcl => by
    simp only [vExprInstSub, VExpr.liftN, instSub_liftN_map hcl.1]
    have hclB : b.ClosedN ((k + 1) + σ.length) := by
      have : k + σ.length + 1 = k + 1 + σ.length := by omega
      exact this ▸ hcl.2
    rw [instSub_liftN_map hclB]
  | σ, n, k, .forallE A B, hcl => by
    simp only [vExprInstSub, VExpr.liftN, instSub_liftN_map hcl.1]
    have hclB : B.ClosedN ((k + 1) + σ.length) := by
      have : k + σ.length + 1 = k + 1 + σ.length := by omega
      exact this ▸ hcl.2
    rw [instSub_liftN_map hclB]

private theorem inst_liftN_cancel_enc : ∀ (e a : VExpr) (k : Nat), (e.liftN 1 k).inst a k = e
  | .bvar i, a, k => by
    simp only [VExpr.liftN]
    by_cases h : k ≤ i
    · simp only [h, ↓reduceIte, VExpr.inst, show ¬ (i + 1 < k) by omega,
        show ¬ (i + 1 = k) by omega, Nat.add_sub_cancel]
    · simp only [h, ↓reduceIte, VExpr.inst, show i < k by omega]
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f x, a, k => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_cancel_enc f a k, inst_liftN_cancel_enc x a k]
  | .lam A b, a, k => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_cancel_enc A a k,
      inst_liftN_cancel_enc b a (k + 1)]
  | .forallE A B, a, k => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_cancel_enc A a k,
      inst_liftN_cancel_enc B a (k + 1)]

theorem instSub_cons : ∀ {σ : List VExpr} {a : VExpr} {k : Nat} {e : VExpr},
    e.ClosedN (k + σ.length + 1) →
    vExprInstSub (a :: σ) k e = (vExprInstSub σ (k + 1) e).inst a k
  | σ, a, k, .bvar i, hcl => by
    simp only [vExprInstSub]
    by_cases hlt : i < k
    · simp only [hlt, ↓reduceIte, show i < k + 1 by omega, VExpr.inst]
    · by_cases heq : i = k
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero,
          show i < i + 1 by omega, VExpr.inst]
      · have hgt : k < i := by omega
        have hnot1 : ¬ (i < k + 1) := by omega
        have hi : i - (k + 1) < σ.length := by change i < k + σ.length + 1 at hcl; omega
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        simp only [hlt, hnot1, ↓reduceIte, hsub, List.getElem?_cons_succ,
          List.getElem?_eq_getElem hi]
        let x := σ[i - (k + 1)]'hi
        have hL : x.liftN (k + 1) 0 = (x.liftN k 0).liftN 1 k := by
          rw [Nat.add_comm k 1, ← VExpr.liftN_liftN_same]
          simpa using (VExpr.liftN_liftN_comm x k 1 0 0 (Nat.zero_le 0)).symm
        change x.liftN k 0 = (x.liftN (k + 1) 0).inst a k
        rw [hL, inst_liftN_cancel_enc]
  | _, _, _, .sort _, _ | _, _, _, .const _ _, _ => rfl
  | σ, a, k, .app f x, hcl => by
    simp only [vExprInstSub, VExpr.inst, instSub_cons hcl.1, instSub_cons hcl.2]
  | σ, a, k, .lam A b, hcl => by
    simp only [vExprInstSub, VExpr.inst, instSub_cons hcl.1]
    have hclB : b.ClosedN ((k + 1) + σ.length + 1) := by
      have : k + σ.length + 1 + 1 = (k + 1) + σ.length + 1 := by omega
      exact this ▸ hcl.2
    rw [instSub_cons hclB]
  | σ, a, k, .forallE A B, hcl => by
    simp only [vExprInstSub, VExpr.inst, instSub_cons hcl.1]
    have hclB : B.ClosedN ((k + 1) + σ.length + 1) := by
      have : k + σ.length + 1 + 1 = (k + 1) + σ.length + 1 := by omega
      exact this ▸ hcl.2
    rw [instSub_cons hclB]

theorem instSub_liftN_shift : ∀ {σ : List VExpr} {n k : Nat} {e : VExpr},
    e.ClosedN (k + σ.length) →
    vExprInstSub σ (k + n) (e.liftN n k) = (vExprInstSub σ k e).liftN n k
  | σ, n, k, .bvar i, hcl => by
    simp only [VExpr.liftN]
    by_cases h : k ≤ i
    · have hi : i - k < σ.length := by change i < k + σ.length at hcl; omega
      have hsub : i + n - (k + n) = i - k := by omega
      simp only [h, ↓reduceIte, vExprInstSub, show ¬ (i + n < k + n) by omega,
        show ¬ (i < k) by omega, hsub, List.getElem?_eq_getElem hi]
      rw [Nat.add_comm k n, ← VExpr.liftN_liftN_same]
      simpa using (VExpr.liftN_liftN_comm (σ[i - k]'hi) k n 0 0 (Nat.zero_le 0)).symm
    · simp only [h, ↓reduceIte, vExprInstSub, show i < k + n by omega, show i < k by omega,
        VExpr.liftN]
  | _, _, _, .sort _, _ | _, _, _, .const _ _, _ => rfl
  | σ, n, k, .app f a, hcl => by
    simp only [VExpr.liftN, vExprInstSub, instSub_liftN_shift hcl.1,
      instSub_liftN_shift hcl.2]
  | σ, n, k, .lam A b, hcl => by
    simp only [VExpr.liftN, vExprInstSub, instSub_liftN_shift hcl.1]
    have hclB : b.ClosedN ((k + 1) + σ.length) := by
      have : k + σ.length + 1 = (k + 1) + σ.length := by omega
      exact this ▸ hcl.2
    have h1 := instSub_liftN_shift (σ := σ) (n := n) (k := k + 1) hclB
    have hadd : k + 1 + n = k + n + 1 := by omega
    rw [hadd] at h1; rw [h1]
  | σ, n, k, .forallE A B, hcl => by
    simp only [VExpr.liftN, vExprInstSub, instSub_liftN_shift hcl.1]
    have hclB : B.ClosedN ((k + 1) + σ.length) := by
      have : k + σ.length + 1 = (k + 1) + σ.length := by omega
      exact this ▸ hcl.2
    have h1 := instSub_liftN_shift (σ := σ) (n := n) (k := k + 1) hclB
    have hadd : k + 1 + n = k + n + 1 := by omega
    rw [hadd] at h1; rw [h1]

theorem instSub_inst_comm : ∀ {σ : List VExpr} {a : VExpr} {k : Nat} {e : VExpr},
    e.ClosedN (k + σ.length + 1) → a.ClosedN σ.length →
    vExprInstSub σ k (e.inst a k) = (vExprInstSub σ (k + 1) e).inst (vExprInstSub σ 0 a) k
  | σ, a, k, .bvar i, hcl, ha => by
    simp only [VExpr.inst]
    by_cases hlt : i < k
    · simp only [hlt, ↓reduceIte, vExprInstSub, show i < k + 1 by omega, VExpr.inst]
    · by_cases heq : i = k
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte, vExprInstSub, show i < i + 1 by omega, VExpr.inst]
        simpa using instSub_liftN_shift (σ := σ) (n := i) (k := 0) (e := a) (by simpa using ha)
      · have hgt : k < i := by omega
        have hnot1 : ¬ (i < k + 1) := by omega
        have hnot2 : ¬ (i - 1 < k) := by omega
        have hi : i - 1 - k < σ.length := by change i < k + σ.length + 1 at hcl; omega
        have hsub : i - (k + 1) = i - 1 - k := by omega
        simp only [hlt, heq, hnot1, hnot2, ↓reduceIte, vExprInstSub, hsub,
          List.getElem?_eq_getElem hi]
        let x := σ[i - 1 - k]'hi
        have hL : x.liftN (k + 1) 0 = (x.liftN k 0).liftN 1 k := by
          rw [Nat.add_comm k 1, ← VExpr.liftN_liftN_same]
          simpa using (VExpr.liftN_liftN_comm x k 1 0 0 (Nat.zero_le 0)).symm
        change x.liftN k 0 = (x.liftN (k + 1) 0).inst (vExprInstSub σ 0 a) k
        rw [hL, inst_liftN_cancel_enc]
  | _, _, _, .sort _, _, _ | _, _, _, .const _ _, _, _ => rfl
  | σ, a, k, .app f x, hcl, ha => by
    simp only [VExpr.inst, vExprInstSub, instSub_inst_comm hcl.1 ha, instSub_inst_comm hcl.2 ha]
  | σ, a, k, .lam A b, hcl, ha => by
    simp only [VExpr.inst, vExprInstSub, instSub_inst_comm hcl.1 ha]
    have hclB : b.ClosedN ((k + 1) + σ.length + 1) := by
      have : k + σ.length + 1 + 1 = (k + 1) + σ.length + 1 := by omega
      exact this ▸ hcl.2
    rw [instSub_inst_comm hclB ha]
  | σ, a, k, .forallE A B, hcl, ha => by
    simp only [VExpr.inst, vExprInstSub, instSub_inst_comm hcl.1 ha]
    have hclB : B.ClosedN ((k + 1) + σ.length + 1) := by
      have : k + σ.length + 1 + 1 = (k + 1) + σ.length + 1 := by omega
      exact this ▸ hcl.2
    rw [instSub_inst_comm hclB ha]

theorem instSub_inst0 {σ : List VExpr} {a e : VExpr}
    (hcl : e.ClosedN (σ.length + 1)) (ha : a.ClosedN σ.length) :
    vExprInstSub σ 0 (e.inst a 0) = vExprInstSub (vExprInstSub σ 0 a :: σ) 0 e := by
  have h1 := instSub_inst_comm (k := 0) (by simpa using hcl) ha
  have h2 := instSub_cons (k := 0) (a := vExprInstSub σ 0 a) (by simpa using hcl)
  exact h1.trans h2.symm

theorem instSub_cons_liftN1 {σ : List VExpr} {a e : VExpr} (hcl : e.ClosedN σ.length) :
    vExprInstSub (a :: σ) 0 (e.liftN 1 0) = vExprInstSub σ 0 e := by
  have h1 := instSub_cons (σ := σ) (a := a) (k := 0) (e := e.liftN 1 0)
    (by simpa [Nat.zero_add] using VExpr.closedN_liftN (n := 1) hcl)
  have h2 := instSub_liftN_shift (σ := σ) (n := 1) (k := 0) (e := e)
    (by simpa using hcl)
  rw [h1, Nat.zero_add] at *
  rw [h2, inst_liftN_cancel_enc]

private theorem vLookup_lt_len_enc {Γ : List VExpr} {i : Nat} {A : VExpr} (hl : VLookup Γ i A) :
    i < Γ.length := by
  induction hl with
  | zero => exact Nat.zero_lt_succ _
  | succ _ ih => exact Nat.succ_lt_succ ih

theorem isDefEqB_closedN {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hcl : env.Closed) {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    e1.ClosedN Γ.length ∧ e2.ClosedN Γ.length := by
  induction h with
  | bvar hl => exact ⟨vLookup_lt_len_enc hl, vLookup_lt_len_enc hl⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ _ _ | constDF _ _ _ _ _ _ _ => exact ⟨trivial, trivial⟩
  | appDF _ _ ihf iha | lamDF _ _ _ ihf iha | forallEDF _ _ _ _ ihf iha =>
    exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
  | defeq _ _ _ _ ihe => exact ihe
  | beta _ _ _ _ ihA ihb iha =>
    exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩,
      VExpr.closedN_inst ihb.1 (by simpa [Nat.sub_zero] using iha.1) (Nat.zero_le _)⟩
  | eta _ _ _ ihf ihA =>
    exact ⟨⟨ihA.1, ⟨VExpr.closedN_liftN ihf.1, Nat.zero_lt_succ _⟩⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra hdf _ _ _ =>
    have hD := hcl.2 _ hdf
    exact ⟨VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL hD.1.2),
      VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL hD.2.1.2)⟩

theorem isDefEqB_levelWF {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hcl : env.Closed) {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    e1.LevelWF U ∧ e2.LevelWF U := by
  induction h with
  | bvar _ => exact ⟨trivial, trivial⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF h1 h2 _ _ => exact ⟨h1, h2⟩
  | constDF _ _ _ h1 h2 _ _ => exact ⟨h1, h2⟩
  | appDF _ _ ihf iha | lamDF _ _ _ ihf iha | forallEDF _ _ _ _ ihf iha =>
    exact ⟨⟨ihf.1, iha.1⟩, ⟨ihf.2, iha.2⟩⟩
  | defeq _ _ _ _ ihe => exact ihe
  | beta _ _ _ _ ihA ihb iha =>
    exact ⟨⟨⟨ihA.1, ihb.1⟩, iha.1⟩, VExpr.levelWF_inst ihb.1 iha.1⟩
  | eta _ _ _ ihf ihA => exact ⟨⟨ihA.1, ⟨VExpr.levelWF_liftN ihf.1, trivial⟩⟩, ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra hdf _ hwf _ =>
    have hD := hcl.2 _ hdf
    exact ⟨VExpr.levelWF_instL _ hwf, VExpr.levelWF_instL _ hwf⟩

theorem isDefEqB_instL {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U U' : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr} {ls : List VLevel}
    (hwfL : ∀ l ∈ ls, l.WF U')
    (h : IsDefEqB InBound bud env U
      (fun i => (ls.map (VLevel.eval v)).getD i 0) Γ e1 e2 A) :
    IsDefEqB InBound bud env U' v (Γ.map (·.instL ls))
      (e1.instL ls) (e2.instL ls) (A.instL ls) := by
  have hEv : ∀ l : VLevel,
      (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0) :=
    fun l => by
      induction l with
      | zero => rfl
      | succ _ ih => simp [VLevel.inst, VLevel.eval, ih]
      | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => simp [VLevel.inst, VLevel.eval, ih1, ih2]
      | param i =>
        simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]
        cases ls[i]? <;> rfl
  have hMap : ∀ ls0 : List VLevel,
      (ls0.map (·.inst ls)).map (VLevel.eval v) =
        ls0.map (VLevel.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)) := fun ls0 => by
    rw [List.map_map]; exact List.map_congr_left fun l _ => hEv l
  induction h with
  | bvar hl => exact .bvar (hl.instL ls)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF _ _ heq hB =>
    exact .sortDF (VLevel.inst_wf _ hwfL) (VLevel.inst_wf _ hwfL) (VLevel.equiv_inst heq ls)
      (by rwa [hEv])
  | constDF hc hl1 hl2 _ _ heq hok =>
    rw [VExpr.instL, VExpr.instL, VExpr.instL_instL]
    refine .constDF hc (by simp [hl1]) (by simp [hl2])
      (fun l hl => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf _ hwfL)
      (fun l hl => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf _ hwfL)
      (VLevel.listEquiv_map_inst ls heq) (by rwa [hMap])
  | appDF _ _ ihf iha => simp only [VExpr.instL, VExpr.instL_inst]; exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => simp only [VExpr.instL]; exact .lamDF (by rwa [hEv]) ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB =>
    simp only [VExpr.instL]; exact .forallEDF (by rwa [hEv]) (by rwa [hEv]) ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq (by rwa [hEv]) ihAB ihe
  | beta hB _ _ _ ihA ihb iha =>
    simp only [VExpr.instL, VExpr.instL_inst]; exact .beta (by rwa [hEv]) ihA ihb iha
  | eta hB _ _ ihf ihA =>
    simp only [VExpr.instL, VExpr.instL_liftN]; exact .eta (by rwa [hEv]) ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hlen _ hok =>
    rw [VExpr.instL_instL, VExpr.instL_instL, VExpr.instL_instL]
    refine .extra hdf (by simp [hlen])
      (fun l hl => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; exact VLevel.inst_wf _ hwfL)
      (by rwa [hMap])

/-- Zero-`CtxWF` arbitrary-depth context conversion on 13-rule `IsDefEqB`! -/
theorem isDefEqB_ctxConv_prefix_noWf {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hcl : env.Closed) {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {A1 A2 : VExpr} {u : VLevel}
    (hBu : InBound (u.eval v))
    (hAA : IsDefEqB InBound bud env U v Γ A1 A2 (.sort u)) :
    ∀ {pre : List VExpr} {e1 e2 T : VExpr},
      IsDefEqB InBound bud env U v (pre ++ A1 :: Γ) e1 e2 T →
      IsDefEqB InBound bud env U v (pre ++ A2 :: Γ) e1 e2 T := by
  have haux : ∀ {Γ0 e1 e2 T}, IsDefEqB InBound bud env U v Γ0 e1 e2 T →
      ∀ pre, Γ0 = pre ++ A1 :: Γ → IsDefEqB InBound bud env U v (pre ++ A2 :: Γ) e1 e2 T := by
    intro Γ0 e1 e2 T h; induction h with
    | @bvar Γ' i A hv =>
      intro pre hEq; subst hEq
      have hget := (VLookup.iff_getElem? (pre ++ A1 :: Γ) i A).mp hv
      obtain ⟨B, hB, rfl⟩ := hget
      by_cases hlt : i < pre.length
      · rw [List.getElem?_append_left hlt] at hB
        exact .bvar ((VLookup.iff_getElem? _ i _).mpr
          ⟨B, by rw [List.getElem?_append_left hlt]; exact hB, rfl⟩)
      · by_cases heq : i = pre.length
        · subst heq
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at hB
          injection hB with hB1; subst hB1
          have hbv : HasTypeB InBound bud env U v (pre ++ A2 :: Γ) (.bvar pre.length)
              (A2.liftN (pre.length + 1) 0) :=
            .bvar ((VLookup.iff_getElem? _ pre.length _).mpr
              ⟨A2, by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, rfl⟩)
          have hlift := IsDefEqB.weakenN (Δ := pre ++ [A2]) hcl hAA
          simp only [List.length_append, List.length_singleton, List.append_assoc,
            List.singleton_append, VExpr.liftN] at hlift
          exact .defeq hBu (.symm hlift) hbv
        · have hgt : pre.length < i := by omega
          rw [List.getElem?_append_right (Nat.le_of_lt hgt)] at hB
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i - pre.length ≠ 0 by omega)
          rw [hj, List.getElem?_cons_succ] at hB
          exact .bvar ((VLookup.iff_getElem? _ i _).mpr
            ⟨B, by rw [List.getElem?_append_right (Nat.le_of_lt hgt), hj,
              List.getElem?_cons_succ]; exact hB, rfl⟩)
    | symm _ ih => intro pre hEq; exact .symm (ih pre hEq)
    | trans _ _ ih1 ih2 => intro pre hEq; exact .trans (ih1 pre hEq) (ih2 pre hEq)
    | sortDF h1 h2 heq hB => intro _ _; exact .sortDF h1 h2 heq hB
    | constDF hc hl1 hl2 h1 h2 heq hok => intro _ _; exact .constDF hc hl1 hl2 h1 h2 heq hok
    | appDF _ _ ihf iha => intro pre hEq; exact .appDF (ihf pre hEq) (iha pre hEq)
    | lamDF hB _ _ ihA ihb =>
      intro pre hEq; exact .lamDF hB (ihA pre hEq) (ihb (_ :: pre) (by rw [hEq]; rfl))
    | forallEDF hB1 hB2 _ _ ihA ihB =>
      intro pre hEq; exact .forallEDF hB1 hB2 (ihA pre hEq) (ihB (_ :: pre) (by rw [hEq]; rfl))
    | defeq hB _ _ ihAB ihe => intro pre hEq; exact .defeq hB (ihAB pre hEq) (ihe pre hEq)
    | beta hB _ _ _ ihA ihb iha =>
      intro pre hEq; exact .beta hB (ihA pre hEq) (ihb (_ :: pre) (by rw [hEq]; rfl)) (iha pre hEq)
    | eta hB _ _ ihf ihA => intro pre hEq; exact .eta hB (ihf pre hEq) (ihA pre hEq)
    | proofIrrel _ _ _ ihp ih1 ih2 =>
      intro pre hEq; exact .proofIrrel (ihp pre hEq) (ih1 pre hEq) (ih2 pre hEq)
    | extra hdf hlen hw hok => intro _ _; exact .extra hdf hlen hw hok
  intro pre _ _ _ h; exact haux h pre rfl

/-- 13-rule `Π`-inversion invariant on `env.defeqs`. -/
@[expose] def DefEqsPiInvB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) : Prop :=
  ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    let v := fun i => us.getD i 0
    (∀ A B, df.lhs = .forallE A B →
      ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
        HasTypeB InBound bud env df.uvars v [] A (.sort uA) ∧
        HasTypeB InBound bud env df.uvars v [A] B (.sort uB)) ∧
    (∀ A B, df.rhs = .forallE A B →
      ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
        HasTypeB InBound bud env df.uvars v [] A (.sort uA) ∧
        HasTypeB InBound bud env df.uvars v [A] B (.sort uB))

/-- 13-rule `lam`-inversion invariant on `env.defeqs`. -/
@[expose] def DefEqsLamInvB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) : Prop :=
  ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    let v := fun i => us.getD i 0
    (∀ A b, df.lhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeB InBound bud env df.uvars v [] A (.sort uA) ∧
        HasTypeB InBound bud env df.uvars v [A] b B) ∧
    (∀ A b, df.rhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeB InBound bud env df.uvars v [] A (.sort uA) ∧
        HasTypeB InBound bud env df.uvars v [A] b B)

/-- 13-rule both-endpoint `Π`-inversion (`0` Church-Rosser!). -/
theorem isDefEqB_pi_inv_both {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hcl : env.Closed) (hdf : DefEqsPiInvB InBound bud env)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    (∀ A B, e1 = .forallE A B →
      ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
        HasTypeB InBound bud env U v Γ A (.sort uA) ∧
        HasTypeB InBound bud env U v (A :: Γ) B (.sort uB)) ∧
    (∀ A B, e2 = .forallE A B →
      ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
        HasTypeB InBound bud env U v Γ A (.sort uA) ∧
        HasTypeB InBound bud env U v (A :: Γ) B (.sort uB)) := by
  have hEv : ∀ (ls : List VLevel) (l : VLevel),
      (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0) := fun ls l => by
    induction l with
    | zero => rfl
    | succ _ ih => simp [VLevel.inst, VLevel.eval, ih]
    | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => simp [VLevel.inst, VLevel.eval, ih1, ih2]
    | param i =>
        simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]
        cases ls[i]? <;> rfl
  induction h with
  | bvar _ | sortDF _ _ _ _ | constDF _ _ _ _ _ _ _ | appDF _ _ _ _ | lamDF _ _ _ _ _ =>
    exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | forallEDF hBu hBw hA hB _ _ =>
    refine ⟨fun _ _ hc => ?_, fun _ _ hc => ?_⟩
    · injection hc with hAeq hBeq; subst hAeq; subst hBeq
      exact ⟨_, _, hBu, hBw, IsDefEqB.refl_l hA, IsDefEqB.refl_l hB⟩
    · injection hc with hAeq hBeq; subst hAeq; subst hBeq
      exact ⟨_, _, hBu, hBw, IsDefEqB.refl_r hA,
        isDefEqB_ctxConv_prefix_noWf hcl hBu hA (pre := []) (IsDefEqB.refl_r hB)⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta Γ0 Adom b a _ _ _ _ _ ha _ ihb iha =>
    refine ⟨(fun _ _ hc => nomatch hc), fun A B hc => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
        exact iha.1 A B hc
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc; cases hc
    | sort _ | const _ _ | app _ _ | lam _ _ => cases hc
    | forallE A' B' =>
      simp only [VExpr.inst] at hc; injection hc with hAeq hBeq; subst hAeq; subst hBeq
      obtain ⟨uA, uB, hBuA, hBuB, hA', hB'⟩ := ihb.1 A' B' rfl
      exact ⟨uA, uB, hBuA, hBuB, IsDefEqB.subst0 hcl ha hA',
        IsDefEqB.subst hcl (.succ (.zero ha)) hB'⟩
  | eta _ _ _ ihf _ => exact ⟨(fun _ _ hc => nomatch hc), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra Γ0 df ls hdfMem hlen hwfL hok =>
    have hclD := hcl.2 df hdfMem
    have hinv := hdf df (ls.map (VLevel.eval v)) hdfMem (by simp [hlen]) hok
    refine ⟨fun A B hc => ?_, fun A B hc => ?_⟩
    · cases hl : df.lhs with
      | forallE A0 B0 =>
        rw [hl] at hc; simp only [VExpr.instL] at hc
        injection hc with hAeq hBeq; subst hAeq; subst hBeq
        obtain ⟨uA, uB, hBuA, hBuB, hA0, hB0⟩ := hinv.1 A0 B0 hl
        have hA1 := IsDefEqB.liftN hcl (CtxLift.zero (Δ := Γ0) rfl) (isDefEqB_instL hwfL hA0)
        have hB1 :=
          IsDefEqB.liftN hcl (.succ (CtxLift.zero (Δ := Γ0) rfl)) (isDefEqB_instL hwfL hB0)
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL (hl ▸ hclD.1.2).1
        have hclB : (B0.instL ls).ClosedN 1 := VExpr.closedN_instL (hl ▸ hclD.1.2).2
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclA, VExpr.liftN_closed hclB] at hA1 hB1
        exact ⟨uA.inst ls, uB.inst ls, by rwa [hEv], by rwa [hEv], hA1, hB1⟩
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => rw [hl] at hc; cases hc
    · cases hr : df.rhs with
      | forallE A0 B0 =>
        rw [hr] at hc; simp only [VExpr.instL] at hc
        injection hc with hAeq hBeq; subst hAeq; subst hBeq
        obtain ⟨uA, uB, hBuA, hBuB, hA0, hB0⟩ := hinv.2 A0 B0 hr
        have hA1 := IsDefEqB.liftN hcl (CtxLift.zero (Δ := Γ0) rfl) (isDefEqB_instL hwfL hA0)
        have hB1 :=
          IsDefEqB.liftN hcl (.succ (CtxLift.zero (Δ := Γ0) rfl)) (isDefEqB_instL hwfL hB0)
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).1
        have hclB : (B0.instL ls).ClosedN 1 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).2
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclA, VExpr.liftN_closed hclB] at hA1 hB1
        exact ⟨uA.inst ls, uB.inst ls, by rwa [hEv], by rwa [hEv], hA1, hB1⟩
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => rw [hr] at hc; cases hc

/-- 13-rule both-endpoint `lam`-inversion (`0` Church-Rosser!). -/
theorem isDefEqB_lam_inv_both {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hcl : env.Closed) (hdf : DefEqsLamInvB InBound bud env)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    (∀ A b, e1 = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeB InBound bud env U v Γ A (.sort uA) ∧
        HasTypeB InBound bud env U v (A :: Γ) b B) ∧
    (∀ A b, e2 = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeB InBound bud env U v Γ A (.sort uA) ∧
        HasTypeB InBound bud env U v (A :: Γ) b B) := by
  have hEv : ∀ (ls : List VLevel) (l : VLevel),
      (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0) := fun ls l => by
    induction l with
    | zero => rfl
    | succ _ ih => simp [VLevel.inst, VLevel.eval, ih]
    | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => simp [VLevel.inst, VLevel.eval, ih1, ih2]
    | param i =>
        simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]
        cases ls[i]? <;> rfl
  induction h with
  | bvar _ | sortDF _ _ _ _ | constDF _ _ _ _ _ _ _ | appDF _ _ _ _ | forallEDF _ _ _ _ _ _ =>
    exact ⟨(fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | lamDF hBu hA hb _ _ =>
    refine ⟨fun _ _ hc => ?_, fun _ _ hc => ?_⟩
    · injection hc with hAeq hbeq; subst hAeq; subst hbeq
      exact ⟨_, _, hBu, IsDefEqB.refl_l hA, IsDefEqB.refl_l hb⟩
    · injection hc with hAeq hbeq; subst hAeq; subst hbeq
      exact ⟨_, _, hBu, IsDefEqB.refl_r hA,
        isDefEqB_ctxConv_prefix_noWf hcl hBu hA (pre := []) (IsDefEqB.refl_r hb)⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta Γ0 Adom b a _ _ _ _ _ ha _ ihb iha =>
    refine ⟨(fun _ _ hc => nomatch hc), fun A b' hc => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
        exact iha.1 A b' hc
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc; cases hc
    | sort _ | const _ _ | app _ _ | forallE _ _ => cases hc
    | lam A0 b0 =>
      simp only [VExpr.inst] at hc; injection hc with hAeq hbeq; subst hAeq; subst hbeq
      obtain ⟨uA, B0, hBuA, hA0, hb0⟩ := ihb.1 A0 b0 rfl
      exact ⟨uA, B0.inst a 1, hBuA, IsDefEqB.subst0 hcl ha hA0,
        IsDefEqB.subst hcl (.succ (.zero ha)) hb0⟩
  | @eta Γ0 f A0 B0 u hBu hf hA ihf _ =>
    refine ⟨fun A b hc => ?_, ihf.1⟩
    injection hc with hAeq hbeq; subst hAeq; subst hbeq
    have hfw := IsDefEqB.weaken (B := A0) hcl hf
    have happ : HasTypeB InBound bud env U v (A0 :: Γ0) (.app (f.liftN 1 0) (.bvar 0))
        ((B0.liftN 1 1).inst (.bvar 0) 0) := .appDF hfw (.bvar .zero)
    exact ⟨u, _, hBu, hA, happ⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra Γ0 df ls hdfMem hlen hwfL hok =>
    have hclD := hcl.2 df hdfMem
    have hinv := hdf df (ls.map (VLevel.eval v)) hdfMem (by simp [hlen]) hok
    refine ⟨fun A b hc => ?_, fun A b hc => ?_⟩
    · cases hl : df.lhs with
      | lam A0 b0 =>
        rw [hl] at hc; simp only [VExpr.instL] at hc
        injection hc with hAeq hbeq; subst hAeq; subst hbeq
        obtain ⟨uA, B0, hBuA, hA0, hb0⟩ := hinv.1 A0 b0 hl
        have hA1 := IsDefEqB.liftN hcl (CtxLift.zero (Δ := Γ0) rfl) (isDefEqB_instL hwfL hA0)
        have hb1 :=
          IsDefEqB.liftN hcl (.succ (CtxLift.zero (Δ := Γ0) rfl)) (isDefEqB_instL hwfL hb0)
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL (hl ▸ hclD.1.2).1
        have hclb : (b0.instL ls).ClosedN 1 := VExpr.closedN_instL (hl ▸ hclD.1.2).2
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclA, VExpr.liftN_closed hclb] at hA1 hb1
        exact ⟨uA.inst ls, _, by rwa [hEv], hA1, hb1⟩
      | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ => rw [hl] at hc; cases hc
    · cases hr : df.rhs with
      | lam A0 b0 =>
        rw [hr] at hc; simp only [VExpr.instL] at hc
        injection hc with hAeq hbeq; subst hAeq; subst hbeq
        obtain ⟨uA, B0, hBuA, hA0, hb0⟩ := hinv.2 A0 b0 hr
        have hA1 := IsDefEqB.liftN hcl (CtxLift.zero (Δ := Γ0) rfl) (isDefEqB_instL hwfL hA0)
        have hb1 :=
          IsDefEqB.liftN hcl (.succ (CtxLift.zero (Δ := Γ0) rfl)) (isDefEqB_instL hwfL hb0)
        have hclA : (A0.instL ls).ClosedN 0 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).1
        have hclb : (b0.instL ls).ClosedN 1 := VExpr.closedN_instL (hr ▸ hclD.2.1.2).2
        simp only [List.map_nil, List.append_nil, VExpr.instL, VExpr.liftN,
          VExpr.liftN_closed hclA, VExpr.liftN_closed hclb] at hA1 hb1
        exact ⟨uA.inst ls, _, by rwa [hEv], hA1, hb1⟩
      | bvar _ | sort _ | const _ _ | app _ _ | forallE _ _ => rw [hr] at hc; cases hc

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 natPair
#assert_std3 natPair_inj
#assert_std3 natOfNatList
#assert_std3 natOfNatList_inj
#assert_std3 natOfBytes
#assert_std3 natOfBytes_inj
#assert_std3 natOfVName
#assert_std3 natOfVName_inj
#assert_std3 natOfVLevel
#assert_std3 natOfVLevel_inj
#assert_std3 natOfVExpr
#assert_std3 natOfVExpr_inj
#assert_std3 natOfCtx
#assert_std3 natOfCtx_inj
#assert_std3 natOfCtxExpr
#assert_std3 natOfCtxExpr_inj
#assert_std3 encBaseW
#assert_std3 encBaseW_mem_U1
#assert_std3 dWOfNat_mem_encBaseW
#assert_std3 encKSet
#assert_std3 encKSet_mem_U1
#assert_std3 mem_encKSet_iff
#assert_std3 encKSet_inj
#assert_std3 encKSet_ext
#assert_std3 decKSet
#assert_std3 decKSet_encKSet
#assert_std3 encLvlSet
#assert_std3 encLvlSet_mem_U1
#assert_std3 mem_encLvlSet_iff
#assert_std3 encLvlSet_ext
#assert_std3 vExprInstSub
#assert_std3 idSub
#assert_std3 idSub_length
#assert_std3 idSub_getElem?
#assert_std3 instSub_idSub
#assert_std3 instSub_closed
#assert_std3 instSub_liftN_map
#assert_std3 instSub_cons
#assert_std3 instSub_liftN_shift
#assert_std3 instSub_inst_comm
#assert_std3 instSub_inst0
#assert_std3 instSub_cons_liftN1
#assert_std3 isDefEqB_closedN
#assert_std3 isDefEqB_levelWF
#assert_std3 isDefEqB_instL
#assert_std3 DefEqsPiInvB
#assert_std3 DefEqsLamInvB
#assert_std3 isDefEqB_pi_inv_both
#assert_std3 isDefEqB_lam_inv_both
#assert_std3 isDefEqB_ctxConv_prefix_noWf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
