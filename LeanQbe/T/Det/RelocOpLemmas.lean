/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocArithLemmas

/-!
# Relocatable-IR Operation Soundness (`checkOpCode_sound_valid` & `checkOp_sound`)

Proves soundness of `checkOpCode` and `checkOp` (`RelocCheck.lean`) with respect to
`evalOp` (`FlatInterp.lean`): every accepted deterministic `OpCode` preserves `RelocEnvRel`
across any `ValidPair` (and hence any `GoodPair`).
-/

namespace LeanQbe.T

public section

/-! ## 3. Main Operation Soundness (`checkOpCode_sound_valid` & `checkOp_sound`) -/

private theorem checkNot_sound_valid {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    (t : Ty) (args : Tup (Arg K) [t]) {vis : List VarInfo}
    (hchk : checkOpCode cfg nv env (.not t) args = some vis)
    {r₁ r₂ : Tup Val [t]}
    (he₁ : evalOp vs₁ ⟨.not t, args⟩ = some r₁) (he₂ : evalOp vs₂ ⟨.not t, args⟩ = some r₂) :
    vis.length = 1 ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + 1) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  cases t with
  | bool =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he₁; cases he₁
    | some a₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, lift1,
          Option.some.injEq] at he₁ he₂
        subst he₁; subst he₂
        dsimp only [checkOpCode] at hchk
        cases hai : argInfo nv env .bool a with
        | none => rw [hai] at hchk; cases hchk
        | some vi =>
          rw [hai] at hchk; dsimp only at hchk; split at hchk
          · next hsc =>
            cases hchk
            obtain ⟨hval, _, hrefs⟩ := argInfo_sound henv hai ha1 ha2
            have heq : a₁ = a₂ := by
              cases hk : vi.kind <;> rw [hk] at hsc hval <;> simp [RKind.isScal] at hsc
              exact hval.1
            subst heq
            refine ⟨rfl, henv.push ⟨rfl, trivial⟩ (fun _ => ?_)⟩
            obtain ⟨ht, hf, hkb⟩ := hrefs rfl
            simp only [cast_eq] at ht hf hkb ⊢
            refine ⟨fun hnt => hf (by cases a₁ <;> simp_all),
              fun hnf => ht (by cases a₁ <;> simp_all), fun kb hmap => ?_⟩
            rw [Option.map_eq_some_iff] at hmap; rcases hmap with ⟨kb0, hkb0, rfl⟩
            rw [hkb kb0 hkb0]
          · cases hchk
  | bits n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he₁; cases he₁
    | some a₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, lift1,
          Option.some.injEq] at he₁ he₂
        subst he₁; subst he₂
        dsimp only [checkOpCode] at hchk
        cases hai : argInfo nv env (.bits n) a with
        | none => rw [hai] at hchk; cases hchk
        | some va =>
          rw [hai] at hchk
          have hva := (argInfo_sound henv hai ha1 ha2).1
          rcases va with ⟨ka, _, _, _⟩
          cases ka with
          | scal sa =>
            rcases hva with ⟨rfl, hsa⟩
            cases sa with
            | range lo hi _ =>
              dsimp only at hchk
              split at hchk
              · next hcond =>
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                cases hchk
                have ha_eq : a₁.toNat = lo := by dsimp only [ScalRel] at hsa; omega
                refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
                dsimp only [ScalRel]
                rw [BitVec.toNat_not, ha_eq]
                exact ⟨Nat.le_refl _, Nat.le_refl _, by simp⟩
              · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
            | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
              cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
          | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
            cases hchk
  | float _ | pair _ _ =>
    dsimp only [checkOpCode] at hchk
    split at hchk
    · next hsc =>
      cases hchk
      dsimp only [evalOp] at he₁ he₂
      cases ha1 : evalArgs vs₁ args with
      | none => rw [ha1] at he₁; cases he₁
      | some va1 =>
        cases ha2 : evalArgs vs₂ args with
        | none => rw [ha2] at he₂; cases he₂
        | some va2 =>
          rw [ha1] at he₁; rw [ha2] at he₂
          simp only [Option.bind_eq_bind, Option.bind_some] at he₁ he₂
          have heq := checkAllScalArgs_sound henv hsc ha1 ha2
          subst heq
          rw [he₁, Option.some.injEq] at he₂
          subst he₂
          exact ⟨rfl, RelocEnvRel.pushVarInfos_ofKind (ts := [_]) henv⟩
    · cases hchk

theorem checkOpCode_sound_valid {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {sig rs : List Ty} (code : OpCode sig rs) (args : Tup (Arg K) sig) {vis : List VarInfo}
    (hchk : checkOpCode cfg nv env code args = some vis)
    {r₁ r₂ : Tup Val rs}
    (he₁ : evalOp vs₁ ⟨code, args⟩ = some r₁) (he₂ : evalOp vs₂ ⟨code, args⟩ = some r₂) :
    vis.length = rs.length ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + rs.length) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  have hfallback : ∀ (hscal : checkAllScalArgs nv env args = true),
      vis = rs.map (fun _ => .ofKind (.scal .any)) →
      vis.length = rs.length ∧
        RelocEnvRel cfg ρ₁ ρ₂ (nv + rs.length) (insertVarInfos env nv vis)
          (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
    intro hscal rfl
    dsimp only [evalOp] at he₁ he₂
    cases ha1 : evalArgs vs₁ args with
    | none => rw [ha1] at he₁; cases he₁
    | some va1 =>
      cases ha2 : evalArgs vs₂ args with
      | none => rw [ha2] at he₂; cases he₂
      | some va2 =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some] at he₁ he₂
        have heq := checkAllScalArgs_sound henv hscal ha1 ha2
        subst heq
        rw [he₁, Option.some.injEq] at he₂
        subst he₂
        exact ⟨List.length_map _, RelocEnvRel.pushVarInfos_ofKind henv⟩
  cases code with
  | copy t =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he₁; cases he₁
    | some a₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, Option.some.injEq]
          at he₁ he₂
        subst he₁; subst he₂
        dsimp only [checkOpCode] at hchk
        cases hai : argInfo nv env t a with
        | none => rw [hai] at hchk; cases hchk
        | some vi =>
          rw [hai] at hchk; cases hchk
          obtain ⟨hval, _, hrefs⟩ := argInfo_sound henv hai ha1 ha2
          exact ⟨rfl, henv.push hval hrefs⟩
  | not t => exact checkNot_sound_valid henv t args hchk he₁ he₂
  | select t =>
    rcases args with ⟨c, a, b, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases hc1 : evalArg vs₁ c with
    | none => rw [hc1] at he₁; cases he₁
    | some c₁ =>
      cases ha1 : evalArg vs₁ a with
      | none => rw [hc1, ha1] at he₁; cases he₁
      | some a₁ =>
        cases hb1 : evalArg vs₁ b with
        | none => rw [hc1, ha1, hb1] at he₁; cases he₁
        | some b₁ =>
          cases hc2 : evalArg vs₂ c with
          | none => rw [hc2] at he₂; cases he₂
          | some c₂ =>
            cases ha2 : evalArg vs₂ a with
            | none => rw [hc2, ha2] at he₂; cases he₂
            | some a₂ =>
              cases hb2 : evalArg vs₂ b with
              | none => rw [hc2, ha2, hb2] at he₂; cases he₂
              | some b₂ =>
                rw [hc1, ha1, hb1] at he₁; rw [hc2, ha2, hb2] at he₂
                simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?,
                  Option.some.injEq] at he₁ he₂
                subst he₁; subst he₂
                dsimp only [checkOpCode] at hchk
                cases hci : argInfo nv env .bool c with
                | none => rw [hci] at hchk; cases hchk
                | some vc =>
                  cases hai : argInfo nv env t a with
                  | none => rw [hci, hai] at hchk; cases hchk
                  | some va =>
                    cases hbi : argInfo nv env t b with
                    | none => rw [hci, hai, hbi] at hchk; cases hchk
                    | some vb =>
                      rw [hci, hai, hbi] at hchk; dsimp only at hchk
                      split at hchk
                      · next hsc =>
                        cases hj : va.kind.join vb.kind with
                        | none => rw [hj] at hchk; cases hchk
                        | some kj =>
                          rw [hj] at hchk; cases hchk
                          have hvc := (argInfo_sound henv hci hc1 hc2).1
                          have hc_eq : c₁ = c₂ := by
                            cases hk : vc.kind <;> rw [hk] at hsc hvc <;>
                              simp [RKind.isScal] at hsc
                            exact hvc.1
                          subst hc_eq
                          have hva := (argInfo_sound henv hai ha1 ha2).1
                          have hvb := (argInfo_sound henv hbi hb1 hb2).1
                          have hsel : ValRel cfg ρ₁ ρ₂ kj t
                              (if c₁ then a₁ else b₁) (if c₁ then a₂ else b₂) := by
                            cases c₁
                            · exact (ValRel.join_sound hj hva hvb).2
                            · exact (ValRel.join_sound hj hva hvb).1
                          exact ⟨rfl, henv.push_ofKind hsel⟩
                      · cases hchk
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he₁; cases he₁
    | some a₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?] at he₁ he₂
        dsimp only [checkOpCode] at hchk
        split at hchk
        · next hle =>
          simp only [hle, ↓reduceIte, Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          have htoNat : (a₁.setWidth n).toNat = a₁.toNat := by
            rw [BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt (Nat.pow_le_pow_right (by decide) hle))]
          cases hai : argInfo nv env (.bits m) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            rw [hai] at hchk
            have hva := (argInfo_sound henv hai ha1 ha2).1
            rcases va with ⟨ka, _, _, _⟩
            cases ka with
            | scal sa =>
              rcases hva with ⟨rfl, hsa⟩
              cases sa with
              | range lo hi st =>
                cases hchk
                exact ⟨rfl, henv.push_ofKind ⟨rfl, by dsimp [ScalRel]; rw [htoNat]; exact hsa⟩⟩
              | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
                simp only at hchk
                split at hchk
                · next hm63 =>
                  cases hchk
                  have hlt := a₁.isLt
                  have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
                  exact ⟨rfl, henv.push_ofKind ⟨rfl, by
                    dsimp [ScalRel]; rw [htoNat]
                    exact ⟨Nat.zero_le _, by omega, Nat.one_dvd _⟩⟩⟩
                · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
            | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
              cases hchk
        · cases hchk
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he₁; cases he₁
    | some a₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?] at he₁ he₂
        dsimp only [checkOpCode] at hchk
        split at hchk
        · next hle =>
          simp only [hle, ↓reduceIte, Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          cases hai : argInfo nv env (.bits m) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            rw [hai] at hchk
            have hva := (argInfo_sound henv hai ha1 ha2).1
            rcases va with ⟨ka, _, _, _⟩
            cases ka with
            | scal sa =>
              rcases hva with ⟨rfl, hsa⟩
              have hbd_n : (a₁.setWidth n).toNat ≤ 2 ^ n - 1 := by
                have hlt := (a₁.setWidth n).isLt
                have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide); omega
              cases sa with
              | range lo hi st =>
                simp only at hchk
                split at hchk
                · next hcond =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  cases hchk
                  have htn : (a₁.setWidth n).toNat = a₁.toNat := by
                    dsimp only [ScalRel] at hsa
                    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
                  exact ⟨rfl, henv.push_ofKind ⟨rfl, by dsimp [ScalRel]; rw [htn]; exact hsa⟩⟩
                · split at hchk
                  · cases hchk
                    exact ⟨rfl, henv.push_ofKind ⟨rfl, Nat.zero_le _, hbd_n, Nat.one_dvd _⟩⟩
                  · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
              | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
                simp only at hchk
                split at hchk
                · cases hchk
                  exact ⟨rfl, henv.push_ofKind ⟨rfl, Nat.zero_le _, hbd_n, Nat.one_dvd _⟩⟩
                · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
            | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
              cases hchk
        · cases hchk
  | ofBool n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he₁; cases he₁
    | some a₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?,
          Option.some.injEq] at he₁ he₂
        subst he₁; subst he₂
        dsimp only [checkOpCode] at hchk
        cases hai : argInfo nv env .bool a with
        | none => rw [hai] at hchk; cases hchk
        | some va =>
          rw [hai] at hchk; dsimp only at hchk; split at hchk
          · next hsc =>
            cases hchk
            have hva := (argInfo_sound henv hai ha1 ha2).1
            have heq : a₁ = a₂ := by
              cases hk : va.kind <;> rw [hk] at hsc hva <;> simp [RKind.isScal] at hsc
              exact hva.1
            subst heq
            refine ⟨rfl, henv.push_ofKind ⟨rfl, ?_⟩⟩
            split
            · next hn1 =>
              have hpow : 2 ≤ 2 ^ n := by
                have := Nat.pow_le_pow_right (n := 2) (by decide) hn1; simpa using this
              have hlt : a₁.toNat < 2 ^ n := by cases a₁ <;> simp <;> omega
              dsimp only [ScalRel]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
              exact ⟨Nat.zero_le _, by cases a₁ <;> simp, Nat.one_dvd _⟩
            · trivial
          · cases hchk
  | shl t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkShlBits_sound henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | lshr t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkLshrBits_sound henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | mul t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkMulBits_sound henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | and t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkAndBits_sound hvp henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | add t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkAddBits_sound hvp henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | sub t =>
    cases t with
    | bits n => rcases args with ⟨a, b, ⟨⟩⟩; exact checkSubBits_sound hvp henv hchk he₁ he₂
    | bool | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | cmp o t m hm =>
    subst hm
    cases t with
    | bits n =>
      rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [evalOp, evalArgs] at he₁ he₂
      cases ha1 : evalArg vs₁ a with
      | none => rw [ha1] at he₁; cases he₁
      | some a₁ =>
        cases hb1 : evalArg vs₁ b with
        | none => rw [ha1, hb1] at he₁; cases he₁
        | some b₁ =>
          cases ha2 : evalArg vs₂ a with
          | none => rw [ha2] at he₂; cases he₂
          | some a₂ =>
            cases hb2 : evalArg vs₂ b with
            | none => rw [ha2, hb2] at he₂; cases he₂
            | some b₂ =>
              rw [ha1, hb1] at he₁; rw [ha2, hb2] at he₂
              simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?, Ty.hasFloat,
                Bool.false_eq_true, ↓reduceIte, liftCmp, cast_eq, Option.some.injEq] at he₁ he₂
              subst he₁; subst he₂
              dsimp only [checkOpCode] at hchk
              cases hai : argInfo nv env (.bits n) a with
              | none => rw [hai] at hchk; cases hchk
              | some va =>
                cases hbi : argInfo nv env (.bits n) b with
                | none => rw [hai, hbi] at hchk; cases hchk
                | some vb =>
                  rw [hai, hbi] at hchk; dsimp only at hchk
                  cases hcb : checkCmpBits cfg n o (argLevel? nv a) (argLevel? nv b)
                      va.kind vb.kind with
                  | none => rw [hcb] at hchk; cases hchk
                  | some vi =>
                    rw [hcb] at hchk; cases hchk
                    obtain ⟨hva, hla, _⟩ := argInfo_sound henv hai ha1 ha2
                    obtain ⟨hvb, hlb, _⟩ := argInfo_sound henv hbi hb1 hb2
                    obtain ⟨hv, htr, hfl, hkb⟩ := checkCmpBits_sound hvp hcb hva hvb hla hlb
                    exact ⟨rfl, henv.push hv (fun _ => ⟨htr, hfl, hkb⟩)⟩
    | bool =>
      rcases args with ⟨a, b, ⟨⟩⟩
      exact checkCmpBool_sound henv hchk he₁ he₂
    | float _ | pair _ _ =>
      dsimp only [checkOpCode] at hchk
      split at hchk
      · next hsc => cases hchk; exact hfallback hsc rfl
      · cases hchk
  | sext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    dsimp only [evalOp, evalArgs] at he₁ he₂
    cases ha1 : evalArg vs₁ a with
    | none => rw [ha1] at he₁; cases he₁
    | some a₁ =>
      cases ha2 : evalArg vs₂ a with
      | none => rw [ha2] at he₂; cases he₂
      | some a₂ =>
        rw [ha1] at he₁; rw [ha2] at he₂
        simp only [Option.bind_eq_bind, Option.bind_some, OpCode.eval?] at he₁ he₂
        dsimp only [checkOpCode] at hchk
        split at hchk
        · next hle =>
          simp only [hle, ↓reduceIte, Option.some.injEq] at he₁ he₂
          subst he₁; subst he₂
          cases hai : argInfo nv env (.bits m) a with
          | none => rw [hai] at hchk; cases hchk
          | some va =>
            rw [hai] at hchk
            have hva := (argInfo_sound henv hai ha1 ha2).1
            rcases va with ⟨ka, _, _, _⟩
            cases ka with
            | scal sa =>
              rcases hva with ⟨rfl, hsa⟩
              cases sa with
              | range lo hi st =>
                dsimp only at hchk
                split at hchk
                · next hcond =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  cases hchk
                  have hmsb : a₁.msb = false := by
                    dsimp only [ScalRel] at hsa
                    rw [BitVec.msb_eq_decide]
                    exact decide_eq_false (by omega)
                  have htoNat : (a₁.signExtend n).toNat = a₁.toNat := by
                    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a₁.isLt
                        (Nat.pow_le_pow_right (by decide) hle))]
                  exact ⟨rfl, henv.push_ofKind ⟨rfl, by dsimp [ScalRel]; rw [htoNat]; exact hsa⟩⟩
                · cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
              | any | regCap _ _ | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ =>
                cases hchk; exact ⟨rfl, henv.push_ofKind ⟨rfl, trivial⟩⟩
            | ptr _ _ | hdr _ _ _ _ | optPtr _ _ | optHdr _ _ | optPtrOff _ | wrapLimit _ =>
              cases hchk
        · cases hchk
  | neg _ | or _ | xor _ | ternlog _ _ | ashr _ | rotl _ | rotr _ | fshl _ | fshr _
  | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _ | blend _ _ _
  | addc _ | subb _ | umulw _ | smulw _ | udiv _ | sdiv _ | urem _ | srem _
  | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _ | mkpair _ _ | unpair _ _ | bitcast _ _ _
  | shufd _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256rnds2 | sha256msg1 | sha256msg2
  | fadd _ | fsub _ | fmul _ | fdiv _ | ffma _ | fsqrt _ | fneg _ | fabs _ | fcmp _ _ _ _
  | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ | prefetch _ =>
    dsimp only [checkOpCode] at hchk
    split at hchk
    · next hsc => cases hchk; exact hfallback hsc rfl
    · cases hchk

/-- Soundness of `checkOp` under `ValidPair` (no `GoodPair` required). -/
theorem checkOp_sound_valid {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hvp : ValidPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {rs : List Ty} (op : Op K rs) {vis : List VarInfo}
    (hchk : checkOp cfg nv env op = some vis)
    {r₁ r₂ : Tup Val rs}
    (he₁ : evalOp vs₁ op = some r₁) (he₂ : evalOp vs₂ op = some r₂) :
    vis.length = rs.length ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + rs.length) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) := by
  unfold checkOp at hchk
  split at hchk
  · cases hchk
  · exact checkOpCode_sound_valid hvp henv op.code op.args hchk he₁ he₂

/-- Soundness of `checkOp`: preserves `RelocEnvRel` after pushing operation outputs onto both
stacks. -/
theorem checkOp_sound {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    (hg : GoodPair cfg ρ₁ ρ₂) {nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)} (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂)
    {rs : List Ty} (op : Op K rs) {vis : List VarInfo}
    (hchk : checkOp cfg nv env op = some vis)
    {r₁ r₂ : Tup Val rs}
    (he₁ : evalOp vs₁ op = some r₁) (he₂ : evalOp vs₂ op = some r₂) :
    vis.length = rs.length ∧
      RelocEnvRel cfg ρ₁ ρ₂ (nv + rs.length) (insertVarInfos env nv vis)
        (pushTup r₁ vs₁) (pushTup r₂ vs₂) :=
  checkOp_sound_valid hg.toValidPair henv op hchk he₁ he₂

end

end LeanQbe.T
