module

public import LeanQbe.T.ZeroPeelLemmas4a
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import Kraken.Mem

/-!
# Helper Lemmas for `LeanQbe.T.ZeroPeel` (Part 4: `widenFillExt` Wrap + Counted Unrolling)

Exports `widenFillExt_wp`, `widenFillExt_callsOk`, `unrollCountedSingle_wf`,
`unrollCountedSingle_wp`, `unrollCountedSingle_callsOk`, `constUnrollSingle_wf`,
`constUnrollSingle_wp`, and `constUnrollSingle_callsOk`.
-/

set_option autoImplicit false
namespace LeanQbe.T
open Std Std.ExtHashMap
namespace ZeroPeel

open PassFlatKit (pushTup_singleton)

/-! ## Section 3: `unrollCountedSingle_wf`, `matchCountedBody_spec`, & `inlineJumpTarget_wp` -/

private theorem matchCountedBody_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {is32 : Bool} {fb : FillBound} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array SymExt} →
    SymExtEnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ (if is32 then i32 else i64) :: GOuter) D = true →
    matchCountedBody is32 env tf = some fb →
    FillBoundWf GOuter is32 fb
  | .let_ op k, GLocal, env, hwf, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchCountedBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      have hk := htf.2; rw [pushTypes_append] at hk
      exact matchCountedBody_wf k (evalSymOpExt_wf hwf op htf.1) hk hm
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t _, GLocal, env, hwf, htf, hm => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchCountedBody] at hm
    split at hm
    · have hcb : SymExtOuterOk GOuter (argToSym is32 env c) := argToSym_wf hwf htf.1.1
      cases hc : argToSym is32 env c <;> rw [hc] at hm hcb <;>
        first
        | cases hm
        | (cases is32 <;> simp at hm; subst hm; exact ⟨rfl, hcb⟩)
    · cases hm
  | .load _ _ _, _, _, _, _, hm | .store _ _ _, _, _, _, _, hm
  | .call _ _ _ _, _, _, _, _, hm | .jump _ _, _, _, _, _, hm
  | .ret _, _, _, _, _, hm | .exit _ _, _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group _ _, _, _, _, _, hm => by
    dsimp only [matchCountedBody] at hm; cases hm

private theorem matchCountedBody_checkTrueArm {rs : List Ty} {is32 : Bool} {fb : FillBound} :
    (tf : TFlat rs) → {env : Array SymExt} →
    matchCountedBody is32 env tf = some fb →
    checkTrueArmCounted is32 env 0 (stripJnzTrue tf) = true
  | .let_ op k, env, hm => by
    dsimp only [matchCountedBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [stripJnzTrue, checkTrueArmCounted]
      rw [Bool.and_eq_true]
      exact ⟨hp, matchCountedBody_checkTrueArm k hm⟩
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz _ t _, env, hm => by
    dsimp only [matchCountedBody] at hm
    split at hm
    · next hc => rw [Bool.and_eq_true] at hc; exact hc.2
    · cases hm
  | .load _ _ _, _, hm | .store _ _ _, _, hm | .call _ _ _ _, _, hm | .jump _ _, _, hm
  | .ret _, _, hm | .exit _ _, _, hm | .hlt, _, hm | .group _ _, _, hm => by
    dsimp only [matchCountedBody] at hm; cases hm

private theorem checkArg_bits_var0 (G : List Ty) (w : Nat) :
    checkArg (.bits w :: G) (.bits w) (.var 0) = true := by
  dsimp only [checkArg, listGet?]
  cases tyDecEq (.bits w) (.bits w) with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

private theorem checkArg_bits_var2 (G : List Ty) (t0 t1 : Ty) (w : Nat) :
    checkArg (t0 :: t1 :: .bits w :: G) (.bits w) (.var 2) = true := by
  dsimp only [checkArg, listGet?]
  cases tyDecEq (.bits w) (.bits w) with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

private theorem unrollCountedSingle_eq_some {unrollN : Nat} {rs ts0 : List Ty}
    {body k res : TFlat rs}
    (hu : unrollCountedSingle unrollN ts0 body k = some res) :
    2 ≤ unrollN ∧ unrollN ≤ 64 ∧
    zpLoops (stripJnzTrue body) = 0 ∧
    zpSize (stripJnzTrue body) ≤
      (if hasStore (stripJnzTrue body) then 64 else unrollPureMaxSize) ∧
    zpSize (stripJnzTrue body) ≤ 64 ∧
    let u :=
      if hasStore (stripJnzTrue body) && zpSize (stripJnzTrue body) ≤ 36 then min unrollN 4
      else min unrollN 2
    2 ≤ u ∧ u ≤ 4 ∧
    ((∃ (initArg bnd : Arg K i32) (isLt : Bool),
        ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()) ∧
        matchCountedBody true #[] body = some (.b32 isLt bnd) ∧
        res = .group (sig := [[i32]]) (.cons body .nil)
          (mkUnrollWrapper 32 isLt initArg bnd body u)) ∨
     (∃ (initArg bnd : Arg K i64) (isLt : Bool),
        ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()) ∧
        matchCountedBody false #[] body = some (.b64 isLt bnd) ∧
        res = .group (sig := [[i64]]) (.cons body .nil)
          (mkUnrollWrapper 64 isLt initArg bnd body u))) := by
  dsimp only [unrollCountedSingle] at hu
  by_cases h1 : (unrollN < 2 || unrollN > 64) = true
  · rw [ite_eq_left h1] at hu; cases hu
  · rw [ite_eq_right h1] at hu
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
    by_cases h2 : (zpLoops (stripJnzTrue body) > 0 || zpJnz (stripJnzTrue body) > 0 ||
        zpSize (stripJnzTrue body) >
          (if hasStore (stripJnzTrue body) then 64 else unrollPureMaxSize)) = true
    · rw [ite_eq_left h2] at hu; cases hu
    · rw [ite_eq_right h2] at hu
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h2
      let u :=
        if hasStore (stripJnzTrue body) && zpSize (stripJnzTrue body) ≤ 36 then min unrollN 4
        else min unrollN 2
      have hu2 : 2 ≤ u := by dsimp only [u]; split <;> omega
      have hu4 : u ≤ 4 := by dsimp only [u]; split <;> omega
      have hNot : ¬ (u < 2) := by omega
      change (if u < 2 then none else _) = some res at hu
      simp only [hNot, ↓reduceIte] at hu
      have h64 : zpSize (stripJnzTrue body) ≤ 64 := by
        cases hS : hasStore (stripJnzTrue body) <;> simp_all [unrollPureMaxSize] <;> omega
      refine ⟨h1.1, h1.2, by omega, h2.2, h64, hu2, hu4, ?_⟩
      rcases ts0 with _ | ⟨t0, _ | _⟩
      · cases hu
      · cases t0 with
        | bits w =>
          by_cases hw32 : w = 32
          · subst hw32
            cases k with
            | jump j args =>
              rename_i tsJ
              rcases tsJ with _ | ⟨tj, _ | _⟩
              · cases hu
              · cases tj with
                | bits wj =>
                  by_cases hwj : wj = 32
                  · subst hwj
                    by_cases hj0 : j = 0
                    · subst hj0; rcases args with ⟨initArg, ⟨⟩⟩
                      cases hm : matchCountedBody true #[] body with
                      | none => simp [hm] at hu
                      | some fb =>
                        cases fb with
                        | b64 _ _ => simp [hm] at hu
                        | b32 isLt bnd =>
                          simp [hm] at hu; subst hu
                          exact Or.inl ⟨initArg, bnd, isLt, rfl, rfl, rfl, by simp⟩
                    · cases j <;> simp_all
                  · simp [hwj] at hu
                | bool | float _ | pair _ _ => cases hu
              · simp at hu
            | let_ _ _ | load _ _ _ | store _ _ _ | call _ _ _ _ | jnz _ _ _ | ret _
            | exit _ _ | hlt | group _ _ => cases hu
          · by_cases hw64 : w = 64
            · subst hw64
              cases k with
              | jump j args =>
                rename_i tsJ
                rcases tsJ with _ | ⟨tj, _ | _⟩
                · cases hu
                · cases tj with
                  | bits wj =>
                    by_cases hwj : wj = 64
                    · subst hwj
                      by_cases hj0 : j = 0
                      · subst hj0; rcases args with ⟨initArg, ⟨⟩⟩
                        cases hm : matchCountedBody false #[] body with
                        | none => simp [hm] at hu
                        | some fb =>
                          cases fb with
                          | b32 _ _ => simp [hm] at hu
                          | b64 isLt bnd =>
                            simp [hm] at hu; subst hu
                            exact Or.inr ⟨initArg, bnd, isLt, rfl, rfl, rfl, by simp⟩
                      · cases j <;> simp_all
                    · simp [hwj] at hu
                  | bool | float _ | pair _ _ => cases hu
                · simp at hu
              | let_ _ _ | load _ _ _ | store _ _ _ | call _ _ _ _ | jnz _ _ _ | ret _
              | exit _ _ | hlt | group _ _ => cases hu
            · simp [hw32, hw64] at hu
        | bool | float _ | pair _ _ => cases hu
      · cases k <;> simp at hu

private theorem wfCheck_mkUnrollWrapper {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {isLt : Bool} {initArg bnd : Arg K (.bits w)}
    {body : TFlat rs} {u : Nat}
    (hInitWf : checkArg GOuter (.bits w) initArg = true)
    (hBndWf : checkArg GOuter (.bits w) bnd = true)
    (hChainWf : (mkUnrollChain (stripJnzTrue body) (.bits w) u).wfCheck
      (.bits w :: GOuter) ([.bits w] :: [.bits w] :: DOuter) = true) :
    (mkUnrollWrapper w isLt initArg bnd body u).wfCheck GOuter ([.bits w] :: DOuter) = true := by
  dsimp only [mkUnrollWrapper]
  have hShiftArg : ∀ (GPre : List Ty) (a : Arg K (.bits w)),
      checkArg GOuter (.bits w) a = true →
      checkArg (GPre ++ GOuter) (.bits w) (tArgShift GPre.length a) = true := fun GPre a ha =>
    (wfCheck_tArgShift GPre GOuter a).trans ha
  have hJump0 : ∀ (GPre : List Ty),
      TFlat.wfCheck (rs := rs) (GPre ++ GOuter) ([.bits w] :: DOuter)
        (.jump (ts := [.bits w]) 0 (tArgShift GPre.length initArg, ())) = true := fun GPre => by
    rw [wfCheck_jump_eq, Bool.and_eq_true]
    rw [listGet?_cons_zero_eq]; dsimp only
    cases listTyDecEq [.bits w] [.bits w] with
    | isFalse h => exact absurd rfl h
    | isTrue _ => exact ⟨rfl, by simp [checkArgs, hShiftArg GPre initArg hInitWf]⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hInitWf, hBndWf⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, hJump0 [.bool]⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hShiftArg [.bool] bnd hBndWf, hShiftArg [.bool] initArg hInitWf⟩, ?_⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_bits_var0 (.bool :: GOuter) w, rfl⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, hJump0 [.bool, .bits w, .bool]⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hShiftArg [.bool, .bits w, .bool] bnd hBndWf, rfl⟩, ?_⟩
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  let G4 : List Ty := [.bits w, .bool, .bits w, .bool] ++ GOuter
  constructor
  · rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hV0 : checkArg (.bits w :: G4) (.bits w) (.var 0) = true := checkArg_bits_var0 G4 w
    have hV1 : checkArg (.bits w :: G4) (.bits w) (.var 1) = true := by
      dsimp only [G4, List.cons_append, checkArg, lookupV, listGet?]
      cases tyDecEq (.bits w) (.bits w) with
      | isTrue _ => rfl
      | isFalse h => exact absurd rfl h
    refine ⟨⟨hV0, hV1⟩, ?_⟩
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hV1b : checkArg (.bool :: .bits w :: G4) (.bits w) (.var 1) = true := by
      dsimp only [checkArg, lookupV, listGet?]
      cases tyDecEq (.bits w) (.bits w) with
      | isTrue _ => rfl
      | isFalse h => exact absurd rfl h
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · rw [wfCheck_let_eq, Bool.and_eq_true]; dsimp only [op1, checkArgs]; rw [Bool.and_true]
      refine ⟨hV1b, ?_⟩
      have hSh := wfCheck_shiftTFlat [.bits w]
        [.bool, .bits w, .bits w, .bool, .bits w, .bool] GOuter
        ([.bits w] :: [.bits w] :: DOuter) (mkUnrollChain (stripJnzTrue body) (.bits w) u)
      rw [List.length_singleton] at hSh; exact hSh.trans hChainWf
    · rw [wfCheck_jump_eq, Bool.and_eq_true]; dsimp only [pushTypes]
      rw [listGet?_cons_succ_eq, listGet?_cons_zero_eq]; dsimp only
      cases listTyDecEq [.bits w] [.bits w] with
      | isFalse h => exact absurd rfl h
      | isTrue _ => exact ⟨rfl, by simpa [G4, checkArgs] using hV1b⟩
  · exact hJump0 [.bits w, .bool, .bits w, .bool]

public theorem unrollCountedSingle_wf {unrollN : Nat} {rs ts0 : List Ty}
    {GOuter : List Ty} {DOuter : List (List Ty)} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollCountedSingle unrollN ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  obtain ⟨_, _, _, _, _, _, _, hCase⟩ := unrollCountedSingle_eq_some hu
  have hEmpty : SymExtEnvWf GOuter [] #[] := ⟨rfl, fun _ h => by cases h⟩
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  have checkCase : ∀ (is32 : Bool) (w : Nat) (hw : IvTy is32 = .bits w)
      (initArg bnd : Arg K (.bits w)) (isLt : Bool) (u : Nat),
      body.wfCheck (pushTypes [.bits w] GOuter) (pushTypes [[.bits w]] DOuter) = true →
      k = .jump (ts := [.bits w]) 0 (initArg, ()) →
      matchCountedBody is32 #[] body = some (mkFBTy is32 isLt (hw ▸ bnd)) →
      (TFlat.group (sig := [[.bits w]]) (.cons body .nil)
        (mkUnrollWrapper w isLt initArg bnd body u)).wfCheck GOuter DOuter = true := by
    intro is32 w hw initArg bnd isLt u hwf1 hkEq hm
    subst hkEq
    have hwf2 := hwf.2; rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf2
    have hInitWf : checkArg GOuter (.bits w) initArg = true := by
      simpa [pushTypes, checkArgs] using hwf2.2
    have hBndWf : checkArg GOuter (.bits w) bnd = true := by
      have hmWf := matchCountedBody_wf (GOuter := GOuter) (D := [[IvTy is32]] ++ DOuter)
        (is32 := is32) body hEmpty (by cases is32 <;> cases hw <;> exact hwf1) hm
      cases is32 <;> cases hw <;> exact hmWf.2
    let step := stripJnzTrue body
    have hStep0 : step.wfCheck (.bits w :: GOuter) ([.bits w] :: DOuter) = true :=
      wfCheck_stripJnzTrue body _ _ (by cases is32 <;> cases hw <;> exact hwf1)
    have hStep1 : step.wfCheck (.bits w :: GOuter) ([.bits w] :: [.bits w] :: DOuter) = true := by
      have hArm := matchCountedBody_checkTrueArm body hm
      have h := wfCheck_checkTrueArmCounted (GOuter := GOuter) (is32 := is32) step
        (GLocal := []) (DPre := []) (DMid := [[IvTy is32]]) (DPost := DOuter) hArm
        (by cases is32 <;> cases hw <;> exact hStep0)
      cases is32 <;> cases hw <;> exact h
    rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
    exact ⟨hwf1, wfCheck_mkUnrollWrapper hInitWf hBndWf
      (wfCheck_mkUnrollChain step (.bits w) hStep1 u)⟩
  rcases hCase with ⟨initArg, bnd, isLt, rfl, rfl, hm, rfl⟩ |
      ⟨initArg, bnd, isLt, rfl, rfl, hm, rfl⟩
  · exact checkCase true 32 rfl initArg bnd isLt _ hwf.1 rfl hm
  · exact checkCase false 64 rfl initArg bnd isLt _ hwf.1 rfl hm

private theorem constUnrollSingle_eq_some {cfg : ZeroPeelConfig} {constEnv : ConstEnv}
    {rs ts0 : List Ty} {body k res : TFlat rs}
    (hc : constUnrollSingle cfg constEnv ts0 body k = some res) :
    zpLoops (stripJnzTrue body) = 0 ∧
    zpJumps 0 (stripJnzFalse body) = 0 ∧
    ((∃ (initArg : Arg K i32) (initVal bndVal : BitVec 32) (isLt : Bool) (trip : Nat),
        ts0 = [i32] ∧ k = .jump (ts := [i32]) 0 (initArg, ()) ∧
        resolveConstVal constEnv initArg = some initVal ∧
        matchCountedBody true #[] body = some (.b32 isLt (.imm bndVal)) ∧
        constTripCount? 32 isLt initVal bndVal = some trip ∧ 1 ≤ trip ∧
        res = letBindTup (ts := [i32]) (.imm initVal, ()) 0
          (mkConstUnrollChain (stripJnzTrue body)
            (unshiftLabelsTFlat 0 (stripJnzFalse body)) i32 trip)) ∨
     (∃ (initArg : Arg K i64) (initVal bndVal : BitVec 64) (isLt : Bool) (trip : Nat),
        ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()) ∧
        resolveConstVal constEnv initArg = some initVal ∧
        matchCountedBody false #[] body = some (.b64 isLt (.imm bndVal)) ∧
        constTripCount? 64 isLt initVal bndVal = some trip ∧ 1 ≤ trip ∧
        res = letBindTup (ts := [i64]) (.imm initVal, ()) 0
          (mkConstUnrollChain (stripJnzTrue body)
            (unshiftLabelsTFlat 0 (stripJnzFalse body)) i64 trip))) := by
  dsimp only [constUnrollSingle] at hc
  split at hc; · cases hc
  split at hc; · cases hc
  rename_i _ hBad
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hBad
  refine ⟨by omega, by omega, ?_⟩
  have unpArm : ∀ (w : Nat) (isLt : Bool) (initArg bnd : Arg K (.bits w)),
      constUnrollArm cfg constEnv w isLt initArg bnd body = some res →
      ∃ (initVal bndVal : BitVec w) (trip : Nat),
        resolveConstVal constEnv initArg = some initVal ∧
        bnd = .imm bndVal ∧ constTripCount? w isLt initVal bndVal = some trip ∧
        1 ≤ trip ∧
        res = letBindTup (ts := [.bits w]) (.imm initVal, ()) 0
          (mkConstUnrollChain (stripJnzTrue body)
            (unshiftLabelsTFlat 0 (stripJnzFalse body)) (.bits w) trip) := by
    intro w isLt initArg bnd ha
    dsimp only [constUnrollArm] at ha
    cases hr : resolveConstVal constEnv initArg with
    | none => simp [hr] at ha
    | some initVal =>
      cases bnd with
      | var _ => simp [hr] at ha
      | imm bndVal =>
        simp only [hr] at ha
        cases ht : constTripCount? w isLt initVal bndVal with
        | none => simp [ht] at ha
        | some trip =>
          simp only [ht] at ha
          split at ha
          · simp only [Option.some.injEq] at ha
            rename_i hCond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
            exact ⟨initVal, bndVal, trip, rfl, rfl, ht, hCond.1.1, ha.symm⟩
          · cases ha
  rcases ts0 with _ | ⟨t0, _ | _⟩
  · cases hc
  · cases t0 with
    | bits w =>
      by_cases hw32 : w = 32
      · subst hw32
        cases k with
        | jump j args =>
          rename_i tsJ
          rcases tsJ with _ | ⟨tj, _ | _⟩
          · cases hc
          · cases tj with
            | bits wj =>
              by_cases hwj : wj = 32
              · subst hwj
                by_cases hj0 : j = 0
                · subst hj0; rcases args with ⟨initArg, ⟨⟩⟩
                  cases hm : matchCountedBody true #[] body with
                  | none => simp [hm] at hc
                  | some fb =>
                    cases fb with
                    | b64 _ _ => simp [hm] at hc
                    | b32 isLt bnd =>
                      simp only [hm] at hc
                      obtain ⟨iv, bv, tr, hrv, rfl, ht, ht1, hEq⟩ := unpArm 32 isLt initArg bnd hc
                      exact Or.inl ⟨initArg, iv, bv, isLt, tr, rfl, rfl, hrv, rfl, ht, ht1, hEq⟩
                · cases j <;> simp_all
              · simp [hwj] at hc
            | bool | float _ | pair _ _ => cases hc
          · simp at hc
        | let_ _ _ | load _ _ _ | store _ _ _ | call _ _ _ _ | jnz _ _ _ | ret _
        | exit _ _ | hlt | group _ _ => cases hc
      · by_cases hw64 : w = 64
        · subst hw64
          cases k with
          | jump j args =>
            rename_i tsJ
            rcases tsJ with _ | ⟨tj, _ | _⟩
            · cases hc
            · cases tj with
              | bits wj =>
                by_cases hwj : wj = 64
                · subst hwj
                  by_cases hj0 : j = 0
                  · subst hj0; rcases args with ⟨initArg, ⟨⟩⟩
                    cases hm : matchCountedBody false #[] body with
                    | none => simp [hm] at hc
                    | some fb =>
                      cases fb with
                      | b32 _ _ => simp [hm] at hc
                      | b64 isLt bnd =>
                        simp only [hm] at hc
                        obtain ⟨iv, bv, tr, hrv, rfl, ht, ht1, hEq⟩ :=
                          unpArm 64 isLt initArg bnd hc
                        exact Or.inr ⟨initArg, iv, bv, isLt, tr, rfl, rfl, hrv, rfl, ht, ht1, hEq⟩
                  · cases j <;> simp_all
                · simp [hwj] at hc
              | bool | float _ | pair _ _ => cases hc
            · simp at hc
          | let_ _ _ | load _ _ _ | store _ _ _ | call _ _ _ _ | jnz _ _ _ | ret _
          | exit _ _ | hlt | group _ _ => cases hc
        · simp [hw32, hw64] at hc
    | bool | float _ | pair _ _ => cases hc
  · cases k <;> simp at hc

public theorem constUnrollSingle_wf {cfg : ZeroPeelConfig} {constEnv : ConstEnv}
    {rs ts0 : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hc : constUnrollSingle cfg constEnv ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  obtain ⟨_, hFlsJ0, hCase⟩ := constUnrollSingle_eq_some hc
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  have checkCase : ∀ (is32 : Bool) (w : Nat) (hw : IvTy is32 = .bits w)
      (initVal : BitVec w) (isLt : Bool) (bnd : Arg K (IvTy is32)) (trip : Nat),
      body.wfCheck (pushTypes [.bits w] GOuter) (pushTypes [[.bits w]] DOuter) = true →
      matchCountedBody is32 #[] body = some (mkFBTy is32 isLt bnd) →
      (letBindTup (ts := [.bits w]) (.imm initVal, ()) 0
        (mkConstUnrollChain (stripJnzTrue body)
          (unshiftLabelsTFlat 0 (stripJnzFalse body)) (.bits w) trip)).wfCheck
        GOuter DOuter = true := by
    intro is32 w hw initVal isLt bnd trip hwf1 hm
    have hStep0 : (stripJnzTrue body).wfCheck (IvTy is32 :: GOuter)
        ([IvTy is32] :: DOuter) = true := by
      have h := wfCheck_stripJnzTrue body (.bits w :: GOuter) ([.bits w] :: DOuter) hwf1
      cases is32 <;> cases hw <;> exact h
    have hFls0 : (stripJnzFalse body).wfCheck (IvTy is32 :: GOuter)
        ([IvTy is32] :: DOuter) = true := by
      have h := wfCheck_stripJnzFalse body (.bits w :: GOuter) ([.bits w] :: DOuter) hwf1
      cases is32 <;> cases hw <;> exact h
    have hExit : (unshiftLabelsTFlat 0 (stripJnzFalse body)).wfCheck
        (IvTy is32 :: GOuter) DOuter = true := by
      have hU := wfCheck_unshiftLabelsTFlat (IvTy is32 :: GOuter) [IvTy is32] [] DOuter
        (stripJnzFalse body) hFlsJ0
      dsimp only [List.length] at hU
      rw [List.nil_append, List.nil_append] at hU; rw [hU]; exact hFls0
    have hArm := matchCountedBody_checkTrueArm body hm
    have hChain := wfCheck_mkConstUnrollChain hArm hStep0 hExit trip
    refine wfCheck_letBindTup (D := DOuter) (ts := [.bits w]) (.imm initVal, ()) []
      GOuter _ rfl ?_
    dsimp only [pushTypes, List.nil_append]
    cases is32 <;> cases hw <;> exact hChain
  rcases hCase with ⟨_, initVal, bndVal, isLt, trip, rfl, rfl, _, hm, _, _, rfl⟩ |
      ⟨_, initVal, bndVal, isLt, trip, rfl, rfl, _, hm, _, _, rfl⟩
  · exact checkCase true 32 rfl initVal isLt (.imm bndVal) trip hwf.1 hm
  · exact checkCase false 64 rfl initVal isLt (.imm bndVal) trip hwf.1 hm

private theorem opCode_wp_totalPure_det : {as rs : List Ty} → (c : OpCode as rs) →
    isTotalPureOp c = true → ∀ (args : Tup Val as) (p : Tup Val rs → Prop),
    c.wp args p →
    ∃ v : Tup Val rs, ∀ q : Tup Val rs → Prop, (q v → c.wp args q) ∧ (c.wp args q → q v)
  | _, _, .copy _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .add t, htot, (_, _, ()), p, hp | _, _, .sub t, htot, (_, _, ()), p, hp
  | _, _, .mul t, htot, (_, _, ()), p, hp | _, _, .shl t, htot, (_, _, ()), p, hp
  | _, _, .lshr t, htot, (_, _, ()), p, hp | _, _, .ashr t, htot, (_, _, ()), p, hp
  | _, _, .rotl t, htot, (_, _, ()), p, hp | _, _, .rotr t, htot, (_, _, ()), p, hp => by
    dsimp only [isTotalPureOp] at htot
    have hf : t.hasFloat = false := by cases ht : t.hasFloat <;> simp_all
    dsimp only [OpCode.wp] at hp ⊢; rw [hf] at hp ⊢; exact ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .neg t, htot, (_, ()), p, hp => by
    dsimp only [isTotalPureOp] at htot
    have hf : t.hasFloat = false := by cases ht : t.hasFloat <;> simp_all
    dsimp only [OpCode.wp] at hp ⊢; rw [hf] at hp ⊢; exact ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .and _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .or _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .xor _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .not _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .ternlog _ _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .fshl _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .fshr _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .clz _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .cls _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .rbit _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .ctz _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .popcnt _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .cmp _ t _ rfl, htot, (_, _, ()), p, hp => by
    dsimp only [isTotalPureOp] at htot
    have hf : t.hasFloat = false := by cases ht : t.hasFloat <;> simp_all
    dsimp only [OpCode.wp] at hp ⊢; rw [hf] at hp ⊢; exact ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .select _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .blend _ _ rfl, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .zext _ _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨fun h => ⟨hp.1, h⟩, fun h => h.2⟩⟩
  | _, _, .sext _ _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨fun h => ⟨hp.1, h⟩, fun h => h.2⟩⟩
  | _, _, .trunc _ _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨fun h => ⟨hp.1, h⟩, fun h => h.2⟩⟩
  | _, _, .ofBool _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .addc _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .subb _, _, (_, _, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .umulw _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .smulw _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .udiv0 _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .sdiv0 _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .mkpair _ _, _, (_, _, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .unpair _ _, _, (_, ()), p, hp => ⟨_, fun _ => ⟨id, id⟩⟩
  | _, _, .bswap _, htot, _, _, _ | _, _, .udiv _, htot, _, _, _
  | _, _, .sdiv _, htot, _, _, _ | _, _, .urem _, htot, _, _, _
  | _, _, .srem _, htot, _, _, _ | _, _, .bitcast _ _ _, htot, _, _, _
  | _, _, .shufd _ _, htot, _, _, _ | _, _, .shufb _, htot, _, _, _
  | _, _, .alignr _ _, htot, _, _, _ | _, _, .blendw _ _, htot, _, _, _
  | _, _, .sha256rnds2, htot, _, _, _ | _, _, .sha256msg1, htot, _, _, _
  | _, _, .sha256msg2, htot, _, _, _ | _, _, .fadd _, htot, _, _, _
  | _, _, .fsub _, htot, _, _, _ | _, _, .fmul _, htot, _, _, _
  | _, _, .fdiv _, htot, _, _, _ | _, _, .ffma _, htot, _, _, _
  | _, _, .fsqrt _, htot, _, _, _ | _, _, .fneg _, htot, _, _, _
  | _, _, .fabs _, htot, _, _, _ | _, _, .fcmp _ _ _ _, htot, _, _, _
  | _, _, .fptoui _ _, htot, _, _, _ | _, _, .fptosi _ _, htot, _, _, _
  | _, _, .uitofp _ _, htot, _, _, _ | _, _, .sitofp _ _, htot, _, _, _
  | _, _, .fcvt _ _, htot, _, _, _ | _, _, .prefetch _, htot, _, _, _
  | _, _, .urem0 _, htot, _, _, _ | _, _, .srem0 _, htot, _, _, _ => by cases htot

private theorem totalPure_let_wp_step
    {vsOuter : List ((t : Ty) × Val t)} {is32 : Bool}
    {iVal : Val (if is32 then i32 else i64)} {vsLocal : List ((t : Ty) × Val t)}
    {env : Array SymExt} (hm : SymExtEnvMatch vsOuter is32 iVal vsLocal env)
    {ts : List Ty} (op : Op K ts) (htot : isTotalPureOp op.code = true)
    {valArgs : Tup (Arg Val) op.sig}
    (hda : denoteArgs (vsLocal ++ ⟨if is32 then i32 else i64, iVal⟩ :: vsOuter) op.args =
      some valArgs)
    {P : Tup Val ts → Prop} (hwp : op.code.wp (vals valArgs) P) :
    ∃ res : Tup Val ts, P res ∧
      SymExtEnvMatch vsOuter is32 iVal (pushTup res vsLocal)
        (env ++ (evalSymOpExt is32 env op).toArray) ∧
      (∀ Q' : Tup Val ts → Prop, Q' res → op.code.wp (vals valArgs) Q') := by
  obtain ⟨v, hDet⟩ := opCode_wp_totalPure_det op.code htot (vals valArgs) P hwp
  have hvEq : op.code.wp (vals valArgs) (fun r => r = v) := (hDet (fun r => r = v)).1 rfl
  obtain ⟨res, hEq, hm'⟩ := evalSymOpExt_wp hm op hda hvEq
  subst hEq
  exact ⟨res, (hDet P).2 hwp, hm', fun Q' hQ => (hDet Q').1 hQ⟩

private theorem stripJnzTrue_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × Cont ts)} {is32 : Bool}
    {iVal : Val (IvTy is32)} {fb : FillBound} {isLt : Bool}
    {bnd : Arg K (IvTy is32)} {bndA : Arg Val (IvTy is32)}
    (hFb : fb = mkFBTy is32 isLt bnd) (hBnd : denoteArg vsOuter bnd = some bndA)
    (hCmp : cmpBoundOk is32 isLt iVal bndA.val) :
    (body : TFlat rs) → {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} →
    {m : Mem 64} →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    matchCountedBody is32 env body = some fb →
    wp Γ Q X (denote Val Cont body (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) ls) m →
    wp Γ Q X (denote Val Cont (stripJnzTrue body) (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) ls) m
  | .let_ op k, _, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchCountedBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [stripJnzTrue]; rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step hEnv op hp hda hwp
        refine hBack _ ?_
        rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzTrue_wp hFb hBnd hCmp k hm' hm hP
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t _, env, vsLocal, m, hEnv, hm, hwp => by
    dsimp only [matchCountedBody] at hm
    split at hm
    · rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cA =>
        rw [hdc] at hwp; dsimp only at hwp; rw [wp_jnz] at hwp
        have hRel := argToSym_correct hEnv c hdc
        cases hc : argToSym is32 env c <;> rw [hc] at hm hRel <;>
          first
          | cases hm
          | (cases is32 <;> simp at hm <;> subst hm <;>
              (dsimp only [mkFBTy] at hFb; cases hFb
               rcases hRel with ⟨_, bndA', hBnd', hCEq⟩; rw [hBnd] at hBnd'; cases hBnd'
               dsimp only [stripJnzTrue]
               exact hwp.1 (by
                 dsimp only [cmpBoundOk] at hCmp; rw [sigma_val_eq hCEq]; exact hCmp)))
    · cases hm
  | .load _ _ _, _, _, _, _, hm, _
  | .store _ _ _, _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, _, hm, _
  | .jump _ _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, hm, _
  | .exit _ _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _
  | .group _ _, _, _, _, _, hm, _ => by
    dsimp only [matchCountedBody] at hm; cases hm

private theorem stripJnzFalse_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × Cont ts)} {is32 : Bool}
    {iVal : Val (IvTy is32)} {fb : FillBound} {isLt : Bool}
    {bnd : Arg K (IvTy is32)} {bndA : Arg Val (IvTy is32)}
    (hFb : fb = mkFBTy is32 isLt bnd) (hBnd : denoteArg vsOuter bnd = some bndA)
    (hCmp : ¬ cmpBoundOk is32 isLt iVal bndA.val) :
    (body : TFlat rs) → {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} →
    {m : Mem 64} →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    matchCountedBody is32 env body = some fb →
    wp Γ Q X (denote Val Cont body (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) ls) m →
    wp Γ Q X (denote Val Cont (stripJnzFalse body) (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) ls) m
  | .let_ op k, _, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchCountedBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [stripJnzFalse]; rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step hEnv op hp hda hwp
        refine hBack _ ?_
        rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzFalse_wp hFb hBnd hCmp k hm' hm hP
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c _ _, env, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchCountedBody] at hm
    split at hm
    · rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cA =>
        rw [hdc] at hwp; dsimp only at hwp; rw [wp_jnz] at hwp
        have hRel := argToSym_correct hEnv c hdc
        cases hc : argToSym is32 env c <;> rw [hc] at hm hRel <;>
          first
          | cases hm
          | (cases is32 <;> simp at hm <;> subst hm <;>
              (dsimp only [mkFBTy] at hFb; cases hFb
               rcases hRel with ⟨_, bndA', hBnd', hCEq⟩; rw [hBnd] at hBnd'; cases hBnd'
               dsimp only [stripJnzFalse]
               exact hwp.2 (Bool.eq_false_iff.mpr (by
                 dsimp only [cmpBoundOk] at hCmp; rw [sigma_val_eq hCEq]; exact hCmp))))
    · cases hm
  | .load _ _ _, _, _, _, _, hm, _
  | .store _ _ _, _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, _, hm, _
  | .jump _ _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, hm, _
  | .exit _ _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _
  | .group _ _, _, _, _, _, hm, _ => by
    dsimp only [matchCountedBody] at hm; cases hm

private theorem checkJoinEntry0_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (IvTy is32)}
    {nextBody : TFlat rs} {JLoop : Cont [IvTy is32]}
    {lsTgtTail : List ((ts : List Ty) × Cont ts)}
    (hNext : ∀ m', JLoop (incLoopVal is32 iVal, ()) m' →
      wp Γ Q X (denote Val Cont nextBody
        (⟨IvTy is32, incLoopVal is32 iVal⟩ :: vsOuter) lsTgtTail) m') :
    (tf : TFlat rs) → {ts1 : List Ty} → {J1 J2 : Cont ts1} →
    (∀ xs1 m1, J1 xs1 m1 → J2 xs1 m1) →
    (lsMid0 : List ((ts : List Ty) × Cont ts)) →
    {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    checkJoinEntry0 is32 env (lsMid0.length + 1) tf = true →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter)
      ((⟨ts1, J1⟩ :: lsMid0) ++ ⟨[IvTy is32], JLoop⟩ :: lsOuter)) m →
    wp Γ Q X (denote Val Cont
      (inlineJumpTarget nextBody (IvTy is32) (lsMid0.length + 1) vsLocal.length tf)
      (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter)
      ((⟨ts1, J2⟩ :: lsMid0) ++ lsTgtTail)) m
  | .let_ (ts := ts) op k, ts1, J1, J2, hJ12, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]
    rw [denote_let_eq] at hwp ⊢
    cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some valArgs =>
      rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
      obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step hEnv op hc.1 hda hwp
      refine hBack _ ?_
      rw [pushTup_append_assoc] at hP ⊢
      have hRec := checkJoinEntry0_wp hNext k hJ12 lsMid0 hc.2 hm' hP
      rw [pushTup_length] at hRec; exact hRec
  | .load t a k, ts1, J1, J2, hJ12, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; dsimp only [inlineJumpTarget]
    rw [denote_load_eq] at hwp ⊢
    cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some a' =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_load] at hwp ⊢
      obtain ⟨v, hv, hk⟩ := hwp; refine ⟨v, hv, ?_⟩
      have hm' := symExtEnvMatch_push_other hEnv (ts := [t]) (v, ()) [SymExt.other]
        rfl (fun _ hs => by simp at hs; exact hs)
      rw [← List.cons_append] at hk ⊢
      exact checkJoinEntry0_wp hNext k hJ12 lsMid0 hc hm' hk
  | .store v a k, ts1, J1, J2, hJ12, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; dsimp only [inlineJumpTarget]
    rw [denote_store_eq] at hwp ⊢
    cases hdv : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) v with
    | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
    | some v' =>
      cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
      | none => rw [hdv, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some a' =>
        rw [hdv, hda] at hwp; dsimp only at hwp ⊢; rw [wp_store] at hwp ⊢
        exact ⟨hwp.1, checkJoinEntry0_wp hNext k hJ12 lsMid0 hc hEnv hwp.2⟩
  | .jnz c t e, ts1, J1, J2, hJ12, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [denote_jnz_eq] at hwp ⊢
    cases hdc : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some c' =>
      rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
      exact ⟨fun ht => checkJoinEntry0_wp hNext t hJ12 lsMid0 hc.1 hEnv (hwp.1 ht),
        fun he => checkJoinEntry0_wp hNext e hJ12 lsMid0 hc.2 hEnv (hwp.2 he)⟩
  | .jump (ts := ts) j args, ts1, J1, J2, hJ12, lsMid0, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkJoinEntry0] at hc
    by_cases hj0 : (j == 0) = true
    · have hjEq0 : j = 0 := beq_iff_eq.mp hj0; subst hjEq0; dsimp only [inlineJumpTarget]
      have hNe : (0 == lsMid0.length + 1) = false := beq_false_of_ne (by omega)
      rw [ite_eq_right (by simp [hNe])]; rw [denote_jump_eq] at hwp ⊢
      cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) args with
      | none =>
        cases hLk : lookupL (⟨ts1, J1⟩ :: lsMid0 ++ ⟨[IvTy is32], JLoop⟩ :: lsOuter) ts 0 with
        | none => rw [hLk] at hwp; exact False.elim (wp_hlt_false hwp)
        | some _ => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some args' =>
        rw [hda] at hwp; dsimp only [List.cons_append, lookupL, listGet?] at hwp ⊢
        cases hDec : listTyDecEq ts1 ts with
        | isFalse hne =>
          have : castListTy ts1 ts J1 = none := by simp [castListTy, hDec]
          rw [this] at hwp; exact False.elim (wp_hlt_false hwp)
        | isTrue heq =>
          subst heq; rw [castListTy_self] at hwp ⊢; dsimp only at hwp ⊢; rw [wp_jump] at hwp ⊢
          exact hJ12 _ _ hwp
    · rw [ite_eq_right hj0] at hc
      by_cases hjT : (j == lsMid0.length + 1) = true
      · have hjEqT : j = lsMid0.length + 1 := beq_iff_eq.mp hjT; subst hjEqT
        rw [ite_eq_left hjT] at hc
        rcases ts with _ | ⟨t0, _ | ⟨t1, tr⟩⟩
        · cases hc
        · cases t0 with
          | bits w =>
            rcases args with ⟨nextArg, ⟨⟩⟩
            dsimp only at hc; rw [Bool.and_eq_true] at hc
            have hw : w = if is32 then 32 else 64 := by simp_all
            subst hw
            cases is32 with
            | true =>
              dsimp only [inlineJumpTarget]
              rw [ite_eq_left hjT, dite_eq_left (by simp [IvTy])]
              rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
              have hLk : lookupL ((⟨ts1, J1⟩ :: lsMid0) ++ ⟨[IvTy true], JLoop⟩ :: lsOuter)
                  [Ty.bits (if true = true then 32 else 64)] (lsMid0.length + 1) = some JLoop := by
                have hLen : (⟨ts1, J1⟩ :: lsMid0).length = lsMid0.length + 1 := by simp
                rw [← hLen, lookupL_append_drop]
                dsimp only [lookupL, listGet?]; exact castListTy_self _ _
              cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
              | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
              | some nextA =>
                rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp
                dsimp only [vals] at hwp
                have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc.2
                have hJVal : JLoop (incLoopVal true iVal, ()) m := by
                  rw [sigma_val_eq hInc] at hwp; exact hwp
                have hda' : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
                    (ts := [IvTy true]) (nextArg, ()) = some (nextA, ()) := by
                  rw [denoteArgs_singleton_eq, hda]
                refine denote_letBindTup_wp (ts := [IvTy true]) (nextArg, ()) []
                  (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m hda' ?_
                have hSh := denote_shiftTFlat Val Cont
                  (shiftLabelsTFlat 0 (lsMid0.length + 1) nextBody)
                  [⟨IvTy true, nextA.val⟩] (vsLocal ++ [⟨IvTy true, iVal⟩]) vsOuter
                  ((⟨ts1, J2⟩ :: lsMid0) ++ lsTgtTail)
                rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
                rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
                dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
                rw [show (⟨IvTy true, nextA.val⟩ : (t : Ty) × Val t) =
                  ⟨IvTy true, incLoopVal true iVal⟩ from hInc]
                have hShL := denote_shiftLabelsTFlat Val Cont nextBody
                  (⟨IvTy true, incLoopVal true iVal⟩ :: vsOuter) []
                  (⟨ts1, J2⟩ :: lsMid0) lsTgtTail
                rw [List.length_nil, List.length_cons, List.nil_append, List.nil_append] at hShL
                rw [List.singleton_append, hShL]; exact hNext m hJVal
            | false =>
              dsimp only [inlineJumpTarget]
              rw [ite_eq_left hjT, dite_eq_left (by simp [IvTy])]
              rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
              have hLk : lookupL ((⟨ts1, J1⟩ :: lsMid0) ++ ⟨[IvTy false], JLoop⟩ :: lsOuter)
                  [Ty.bits (if false = true then 32 else 64)] (lsMid0.length + 1) = some JLoop := by
                have hLen : (⟨ts1, J1⟩ :: lsMid0).length = lsMid0.length + 1 := by simp
                rw [← hLen, lookupL_append_drop]
                dsimp only [lookupL, listGet?]; exact castListTy_self _ _
              cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
              | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
              | some nextA =>
                rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp
                dsimp only [vals] at hwp
                have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc.2
                have hJVal : JLoop (incLoopVal false iVal, ()) m := by
                  rw [sigma_val_eq hInc] at hwp; exact hwp
                have hda' : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
                    (ts := [IvTy false]) (nextArg, ()) = some (nextA, ()) := by
                  rw [denoteArgs_singleton_eq, hda]
                refine denote_letBindTup_wp (ts := [IvTy false]) (nextArg, ()) []
                  (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m hda' ?_
                have hSh := denote_shiftTFlat Val Cont
                  (shiftLabelsTFlat 0 (lsMid0.length + 1) nextBody)
                  [⟨IvTy false, nextA.val⟩] (vsLocal ++ [⟨IvTy false, iVal⟩]) vsOuter
                  ((⟨ts1, J2⟩ :: lsMid0) ++ lsTgtTail)
                rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
                rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
                dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
                rw [show (⟨IvTy false, nextA.val⟩ : (t : Ty) × Val t) =
                  ⟨IvTy false, incLoopVal false iVal⟩ from hInc]
                have hShL := denote_shiftLabelsTFlat Val Cont nextBody
                  (⟨IvTy false, incLoopVal false iVal⟩ :: vsOuter) []
                  (⟨ts1, J2⟩ :: lsMid0) lsTgtTail
                rw [List.length_nil, List.length_cons, List.nil_append, List.nil_append] at hShL
                rw [List.singleton_append, hShL]; exact hNext m hJVal
          | bool | float _ | pair _ _ => cases hc
        · simp at hc
      · rw [ite_eq_right hjT] at hc; cases hc
  | .call _ _ _ _, _, _, _, _, _, _, _, _, hc, _, _ | .ret _, _, _, _, _, _, _, _, _, hc, _, _
  | .exit _ _, _, _, _, _, _, _, _, _, hc, _, _ | .hlt, _, _, _, _, _, _, _, _, hc, _, _
  | .group _ _, _, _, _, _, _, _, _, _, hc, _, _ => by
    dsimp only [checkJoinEntry0] at hc; cases hc

private theorem checkTrueArmCounted_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {iVal : Val (IvTy is32)}
    {nextBody : TFlat rs} {JLoop : Cont [IvTy is32]}
    {lsTgtTail : List ((ts : List Ty) × Cont ts)}
    (hNext : ∀ m', JLoop (incLoopVal is32 iVal, ()) m' →
      wp Γ Q X (denote Val Cont nextBody
        (⟨IvTy is32, incLoopVal is32 iVal⟩ :: vsOuter) lsTgtTail) m') :
    (tf : TFlat rs) → (lsMid : List ((ts : List Ty) × Cont ts)) →
    {env : Array SymExt} → {vsLocal : List ((t : Ty) × Val t)} → {m : Mem 64} →
    checkTrueArmCounted is32 env lsMid.length tf = true →
    SymExtEnvMatch vsOuter is32 iVal vsLocal env →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter)
      (lsMid ++ ⟨[IvTy is32], JLoop⟩ :: lsOuter)) m →
    wp Γ Q X (denote Val Cont
      (inlineJumpTarget nextBody (IvTy is32) lsMid.length vsLocal.length tf)
      (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter)
      (lsMid ++ lsTgtTail)) m
  | .let_ (ts := ts) op k, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]
    rw [denote_let_eq] at hwp ⊢
    cases hda : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) op.args with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some valArgs =>
      rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
      obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step hEnv op hc.1 hda hwp
      refine hBack _ ?_
      rw [pushTup_append_assoc] at hP ⊢
      have hRec := checkTrueArmCounted_wp hNext k lsMid hc.2 hm' hP
      rw [pushTup_length] at hRec; exact hRec
  | .load t a k, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc
    dsimp only [inlineJumpTarget]
    rw [denote_load_eq] at hwp ⊢
    cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
    | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
    | some a' =>
      rw [hda] at hwp; dsimp only at hwp ⊢; rw [wp_load] at hwp ⊢
      obtain ⟨v, hv, hk⟩ := hwp
      refine ⟨v, hv, ?_⟩
      have hm' := symExtEnvMatch_push_other hEnv (ts := [t]) (v, ()) [SymExt.other]
        rfl (fun _ hs => by simp at hs; exact hs)
      rw [← List.cons_append] at hk ⊢
      exact checkTrueArmCounted_wp hNext k lsMid hc hm' hk
  | .store v a k, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; dsimp only [inlineJumpTarget]
    rw [denote_store_eq] at hwp ⊢
    cases hdv : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) v with
    | none => rw [hdv] at hwp; exact False.elim (wp_hlt_false hwp)
    | some v' =>
      cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) a with
      | none => rw [hdv, hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some a' =>
        rw [hdv, hda] at hwp; dsimp only at hwp ⊢; rw [wp_store] at hwp ⊢
        exact ⟨hwp.1, checkTrueArmCounted_wp hNext k lsMid hc hEnv hwp.2⟩
  | .jnz c t e, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [inlineJumpTarget]; rw [denote_jnz_eq] at hwp ⊢
    cases hdc : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) c with
    | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
    | some c' =>
      rw [hdc] at hwp; dsimp only at hwp ⊢; rw [wp_jnz] at hwp ⊢
      exact ⟨fun ht => checkTrueArmCounted_wp hNext t lsMid hc.1 hEnv (hwp.1 ht),
        fun he => checkTrueArmCounted_wp hNext e lsMid hc.2 hEnv (hwp.2 he)⟩
  | .jump (ts := ts) j args, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    dsimp only [checkTrueArmCounted] at hc; rw [Bool.and_eq_true] at hc
    have hjT : (j == lsMid.length) = true := hc.1
    have hjEq : j = lsMid.length := beq_iff_eq.mp hjT; subst hjEq
    rcases ts with _ | ⟨t0, _ | ⟨t1, tr⟩⟩
    · cases hc.2
    · cases t0 with
      | bits w =>
        rcases args with ⟨nextArg, ⟨⟩⟩
        have hc2 := hc.2; dsimp only at hc2; rw [Bool.and_eq_true] at hc2
        have hw : w = if is32 then 32 else 64 := by simp_all
        subst hw
        cases is32 with
        | true =>
          dsimp only [inlineJumpTarget]; rw [ite_eq_left hjT, dite_eq_left (by simp [IvTy])]
          rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
          have hLk : lookupL (lsMid ++ ⟨[IvTy true], JLoop⟩ :: lsOuter)
              [Ty.bits (if true = true then 32 else 64)] lsMid.length = some JLoop := by
            rw [lookupL_append_drop]; dsimp only [lookupL, listGet?]; exact castListTy_self _ _
          cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
          | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
          | some nextA =>
            rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp; dsimp only [vals] at hwp
            have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc2.2
            have hJVal : JLoop (incLoopVal true iVal, ()) m := by
              rw [sigma_val_eq hInc] at hwp; exact hwp
            have hda' : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
                (ts := [IvTy true]) (nextArg, ()) = some (nextA, ()) := by
              rw [denoteArgs_singleton_eq, hda]
            refine denote_letBindTup_wp (ts := [IvTy true]) (nextArg, ()) []
              (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m hda' ?_
            have hSh := denote_shiftTFlat Val Cont (shiftLabelsTFlat 0 lsMid.length nextBody)
              [⟨IvTy true, nextA.val⟩] (vsLocal ++ [⟨IvTy true, iVal⟩]) vsOuter (lsMid ++ lsTgtTail)
            rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
            rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
            dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
            rw [show (⟨IvTy true, nextA.val⟩ : (t : Ty) × Val t) =
              ⟨IvTy true, incLoopVal true iVal⟩ from hInc]
            have hShL := denote_shiftLabelsTFlat Val Cont nextBody
              (⟨IvTy true, incLoopVal true iVal⟩ :: vsOuter) [] lsMid lsTgtTail
            rw [List.length_nil, List.nil_append, List.nil_append] at hShL
            rw [List.singleton_append, hShL]; exact hNext m hJVal
        | false =>
          dsimp only [inlineJumpTarget]; rw [ite_eq_left hjT, dite_eq_left (by simp [IvTy])]
          rw [denote_jump_eq, denoteArgs_singleton_eq] at hwp
          have hLk : lookupL (lsMid ++ ⟨[IvTy false], JLoop⟩ :: lsOuter)
              [Ty.bits (if false = true then 32 else 64)] lsMid.length = some JLoop := by
            rw [lookupL_append_drop]; dsimp only [lookupL, listGet?]; exact castListTy_self _ _
          cases hda : denoteArg (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) nextArg with
          | none => rw [hLk, hda] at hwp; exact False.elim (wp_hlt_false hwp)
          | some nextA =>
            rw [hLk, hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp; dsimp only [vals] at hwp
            have hInc := matchInc1Ext_correct (argToSym_correct hEnv nextArg hda) hc2.2
            have hJVal : JLoop (incLoopVal false iVal, ()) m := by
              rw [sigma_val_eq hInc] at hwp; exact hwp
            have hda' : denoteArgs (vsLocal ++ ⟨_, iVal⟩ :: vsOuter)
                (ts := [IvTy false]) (nextArg, ()) = some (nextA, ()) := by
              rw [denoteArgs_singleton_eq, hda]
            refine denote_letBindTup_wp (ts := [IvTy false]) (nextArg, ()) []
              (vsLocal ++ ⟨_, iVal⟩ :: vsOuter) _ _ m hda' ?_
            have hSh := denote_shiftTFlat Val Cont (shiftLabelsTFlat 0 lsMid.length nextBody)
              [⟨IvTy false, nextA.val⟩] (vsLocal ++ [⟨IvTy false, iVal⟩]) vsOuter
              (lsMid ++ lsTgtTail)
            rw [List.length_singleton, List.length_append, List.length_singleton] at hSh
            rw [List.append_assoc, List.singleton_append, List.singleton_append] at hSh
            dsimp only [vals, pushTup]; rw [List.nil_append, hSh]
            rw [show (⟨IvTy false, nextA.val⟩ : (t : Ty) × Val t) =
              ⟨IvTy false, incLoopVal false iVal⟩ from hInc]
            have hShL := denote_shiftLabelsTFlat Val Cont nextBody
              (⟨IvTy false, incLoopVal false iVal⟩ :: vsOuter) [] lsMid lsTgtTail
            rw [List.length_nil, List.nil_append, List.nil_append] at hShL
            rw [List.singleton_append, hShL]; exact hNext m hJVal
      | bool | float _ | pair _ _ => cases hc.2
    · have h2 := hc.2; simp at h2
  | .group (sig := [ts1]) (.cons b1 .nil) k, lsMid, env, vsLocal, m, hc, hEnv, hwp => by
    rw [checkTrueArmCounted_group_one] at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    let vsAll := vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter
    let lsSrc := lsMid ++ ⟨[IvTy is32], JLoop⟩ :: lsOuter
    let lsTgt := lsMid ++ lsTgtTail
    let b1' := inlineJumpTarget nextBody (IvTy is32) (lsMid.length + 1)
      (vsLocal.length + ts1.length) b1
    let k' := inlineJumpTarget nextBody (IvTy is32) (lsMid.length + 1) vsLocal.length k
    change wp Γ Q X (denote Val Cont
      (.group (sig := [ts1]) (.cons b1' .nil) k') vsAll lsTgt) m
    let bodies1 : Tup Cont [ts1] → Blocks Val Cont rs [ts1] := fun Js =>
      denoteB Val Cont (.cons b1 .nil) vsAll (pushTup Js lsSrc)
    let bodies2 : Tup Cont [ts1] → Blocks Val Cont rs [ts1] := fun Js =>
      denoteB Val Cont (.cons b1' .nil) vsAll (pushTup Js lsTgt)
    have hG := ctx_diagV_of_vs (vs := vsAll)
    have hD1 := ctx_monoD_of_ls (ls := lsSrc)
    have hD2 := ctx_monoD_of_ls (ls := lsTgt)
    have hRV := ctxRel_refl_vs (vs := vsAll)
    have hRL1 := ctxRel_refl_ls (ls := lsSrc)
    have hRL2 := ctxRel_refl_ls (ls := lsTgt)
    have hWfB1 (Js₁ Js₂ : Tup Cont [ts1]) :
        WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vsAll)
          (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) lsSrc)
          (bodies1 Js₁) (bodies1 Js₂) :=
      denoteB_wf (.cons b1 .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL1)
    have hWfB2 (Js₁ Js₂ : Tup Cont [ts1]) :
        WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vsAll)
          (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) lsTgt)
          (bodies2 Js₁) (bodies2 Js₂) :=
      denoteB_wf (.cons b1' .nil) hRV (ctxRel_pushTup Js₁ Js₂ hRL2)
    rw [denote_group_eq] at hwp ⊢
    rw [wp_group_iff hG hD1 hWfB1 (fun Js₁ Js₂ =>
      denote_wf k hRV (ctxRel_pushTup Js₁ Js₂ hRL1))] at hwp
    rw [wp_group_iff hG hD2 hWfB2 (fun Js₁ Js₂ =>
      denote_wf k' hRV (ctxRel_pushTup Js₁ Js₂ hRL2))]
    let J1 : Cont ts1 := (lfp Γ Q X bodies1).fst
    let J2 : Cont ts1 := (lfp Γ Q X bodies2).fst
    have hPush1 : pushTup (lfp Γ Q X bodies1) lsSrc = ⟨ts1, J1⟩ :: lsSrc := by
      cases hEq : lfp Γ Q X bodies1 with
      | mk jl u => cases u; dsimp only [J1]; rw [hEq]; rfl
    have hPush2 : pushTup (lfp Γ Q X bodies2) lsTgt = ⟨ts1, J2⟩ :: lsTgt := by
      cases hEq : lfp Γ Q X bodies2 with
      | mk jl u => cases u; dsimp only [J2]; rw [hEq]; rfl
    have hCl2 := lfp_closed (Γ := Γ) (Q := Q) (X := X) hG hD2 hWfB2
    rw [closed_iff] at hCl2
    have hCl12 : Closed Γ Q X (bodies1 (J2, ())) (J2, ()) := by
      rw [closed_iff]
      intro _ i xs1 m1 hb1
      cases i with
      | here =>
        change wp Γ Q X (denote Val Cont b1 (pushTup xs1 vsAll)
          (pushTup (as := [ts1]) (J2, ()) lsSrc)) m1 at hb1
        have hEnv1 := symExtEnvMatch_push_other hEnv (ts := ts1) xs1 (ts1.map fun _ => .other)
          (by rw [List.length_map]) (fun _ hs => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; rfl)
        have hb1' := checkTrueArmCounted_wp hNext b1 (⟨ts1, J2⟩ :: lsMid) hc.1.2 hEnv1
          (by rw [← pushTup_append_assoc]; exact hb1)
        rw [List.length_cons, pushTup_length] at hb1'
        exact hCl2 .here xs1 m1 (by
          change wp Γ Q X (denote Val Cont b1' (pushTup xs1 vsAll)
            (pushTup (lfp Γ Q X bodies2) lsTgt)) m1
          rw [hPush2]; dsimp only [vsAll, lsTgt]; rw [pushTup_append_assoc]; exact hb1')
      | there j => exact nomatch j
    have hJ12 : ∀ xs1 m1, J1 xs1 m1 → J2 xs1 m1 := fun xs1 m1 hj =>
      lfp_le hCl12 .here xs1 m1 hj
    rw [hPush1] at hwp; rw [hPush2]
    exact checkJoinEntry0_wp hNext k hJ12 lsMid hc.2 hEnv hwp
  | .group .nil _, _, _, _, _, hc, _, _
  | .group (.cons _ (.cons _ _)) _, _, _, _, _, hc, _, _
  | .call _ _ _ _, _, _, _, _, hc, _, _ | .ret _, _, _, _, _, hc, _, _
  | .exit _ _, _, _, _, _, hc, _, _ | .hlt, _, _, _, _, hc, _, _ => by
    change false = true at hc; cases hc

/-! ## Section 4: `mkUnrollChain_wp`, `unrollCountedSingle_wp`, & `unrollCountedSingle_callsOk` -/


private theorem liftOp_sub_args_wp {w : Nat} (hw : w = 32 ∨ w = 64) {a b : Arg Val (.bits w)}
    {P : Tup Val [.bits w] → Prop} (h : P (a.val - b.val, ())) :
    OpCode.wp (.sub (.bits w)) (vals (ts := [.bits w, .bits w]) (a, b, ())) P := by
  rcases hw with rfl | rfl <;> exact h

private theorem liftOp_cmp_args_wp {w : Nat} (hw : w = 32 ∨ w = 64) {o : CmpOp}
    {a b : Arg Val (.bits w)} {P : Tup Val [Ty.bool] → Prop}
    (h : P (o.evalBits a.val b.val, ())) :
    OpCode.wp (.cmp o (.bits w) Ty.bool rfl)
      (vals (ts := [.bits w, .bits w]) (a, b, ())) P := by
  rcases hw with rfl | rfl <;> exact h

private theorem mkUnrollChain_succ_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {body : TFlat rs} {isLt : Bool}
    {bnd : Arg K (IvTy is32)} {bndA : Arg Val (IvTy is32)}
    {JLoop JUnr : Cont [IvTy is32]}
    (hm : matchCountedBody is32 #[] body = some (mkFBTy is32 isLt bnd))
    (hdBnd : denoteArg vsOuter bnd = some bndA)
    (hStepLoop : ∀ (i' : Val (IvTy is32)) (m' : Mem 64),
      JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont body
        (⟨IvTy is32, i'⟩ :: vsOuter)
        (⟨[IvTy is32], JLoop⟩ :: lsOuter)) m')
    {i0 : Val (IvTy is32)}
    (hDone : ∀ (iEnd : Val (IvTy is32)) (mEnd : Mem 64),
      bvToNatW i0 < bvToNatW iEnd → bvToNatW iEnd ≤ bvToNatW bndA.val →
      JLoop (iEnd, ()) mEnd → JUnr (iEnd, ()) mEnd) :
    ∀ (k : Nat) (iCur : Val (IvTy is32)) (mCur : Mem 64),
      bvToNatW i0 ≤ bvToNatW iCur →
      bvToNatW iCur + (k + 1) ≤ bvToNatW bndA.val →
      JLoop (iCur, ()) mCur →
      wp Γ Q X (denote Val Cont
        (mkUnrollChain (stripJnzTrue body) (IvTy is32) (k + 1))
        (⟨IvTy is32, iCur⟩ :: vsOuter)
        (⟨[IvTy is32], JUnr⟩ ::
          ⟨[IvTy is32], JLoop⟩ :: lsOuter)) mCur
  | k, iCur, mCur, h0Le, hSumLe, hJC => by
    have hiLt : bvToNatW iCur < bvToNatW bndA.val := by omega
    have hCmp : cmpBoundOk is32 isLt iCur bndA.val := by
      have hLe : bvToNatW iCur ≤ bvToNatW bndA.val := Nat.le_of_lt hiLt
      cases is32 with
      | true =>
        dsimp only [bvToNatW] at hiLt hLe
        dsimp only [cmpBoundOk]; cases isLt
        · exact decide_eq_true (BitVec.le_def.mpr hLe)
        · exact decide_eq_true (BitVec.lt_def.mpr hiLt)
      | false =>
        dsimp only [bvToNatW] at hiLt hLe
        dsimp only [cmpBoundOk]; cases isLt
        · exact decide_eq_true (BitVec.le_def.mpr hLe)
        · exact decide_eq_true (BitVec.lt_def.mpr hiLt)
    have hSrc := stripJnzTrue_wp (ls := ⟨[IvTy is32], JLoop⟩ :: lsOuter)
      rfl hdBnd hCmp body symExtEnvMatch_empty hm (hStepLoop iCur mCur hJC)
    have hArm := matchCountedBody_checkTrueArm body hm
    have hNextInc : bvToNatW (incLoopVal is32 iCur) = bvToNatW iCur + 1 := by
      have hSLt : bvToNatW iCur + 1 < 2 ^ (if is32 then 32 else 64) :=
        Nat.lt_of_le_of_lt (by omega) (bvToNatW_lt bndA.val)
      cases is32 with
      | true =>
        have h1Lt : 1 < 2 ^ 32 := by decide
        dsimp only [incLoopVal, bvToNatW]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1Lt,
          Nat.mod_eq_of_lt (by simpa [bvToNatW] using hSLt)]
      | false =>
        have h1Lt : 1 < 2 ^ 64 := by decide
        dsimp only [incLoopVal, bvToNatW]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1Lt,
          Nat.mod_eq_of_lt (by simpa [bvToNatW] using hSLt)]
    have hNextSpec : ∀ m', JLoop (incLoopVal is32 iCur, ()) m' →
        wp Γ Q X (denote Val Cont
          (mkUnrollChain (stripJnzTrue body) (IvTy is32) k)
          (⟨IvTy is32, incLoopVal is32 iCur⟩ :: vsOuter)
          (⟨[IvTy is32], JUnr⟩ ::
            (⟨[IvTy is32], JLoop⟩ :: lsOuter))) m' := by
      intro m' hJN
      cases k with
      | zero =>
        dsimp only [mkUnrollChain]
        have hV0 : denoteArg (⟨IvTy is32, incLoopVal is32 iCur⟩ :: vsOuter)
            (.var 0 : Arg K (IvTy is32)) =
            some (.var (incLoopVal is32 iCur)) := by
          dsimp only [denoteArg, lookupV]; rw [listGet?_cons_zero_eq]; dsimp only
          rw [PassFlatKit.castTy_self]
        rw [denote_jump_eq, denoteArgs_singleton_eq, hV0]
        have hLk : lookupL (⟨[IvTy is32], JUnr⟩ :: ⟨[IvTy is32], JLoop⟩ :: lsOuter)
            [IvTy is32] 0 = some JUnr := by
          dsimp only [lookupL]; rw [listGet?_cons_zero_eq]; dsimp only; exact castListTy_self _ _
        rw [hLk]; dsimp only; rw [wp_jump]
        exact hDone (incLoopVal is32 iCur) m' (by omega) (by omega) hJN
      | succ k' =>
        exact mkUnrollChain_succ_wp hm hdBnd hStepLoop hDone k' (incLoopVal is32 iCur) m'
          (by omega) (by omega) hJN
    have hRes := checkTrueArmCounted_wp hNextSpec (stripJnzTrue body) [] hArm
      symExtEnvMatch_empty hSrc
    simpa [mkUnrollChain] using hRes

private theorem unrollCountedSingle_wp_core {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {w : Nat} (hwEq : w = 32 ∨ w = 64) {isLt : Bool}
    {initArg bnd : Arg K (.bits w)} {initA bndA : Arg Val (.bits w)} {u : Nat}
    (_hu2 : 2 ≤ u) (hu4 : u ≤ 4) {body : TFlat rs} {m : Mem 64}
    (hdInit : denoteArg vs initArg = some initA) (hdBnd : denoteArg vs bnd = some bndA)
    {JLoop : Cont [.bits w]} (hJInit : JLoop (initA.val, ()) m)
    (hChainWp : ∀ (JUnr : Cont [.bits w]) (i' : BitVec w) (m' : Mem 64),
      i'.toNat + u ≤ bndA.val.toNat → JLoop (i', ()) m' →
      (∀ (iEnd : BitVec w) (mEnd : Mem 64),
        i'.toNat < iEnd.toNat → iEnd.toNat ≤ bndA.val.toNat →
        JLoop (iEnd, ()) mEnd → JUnr (iEnd, ()) mEnd) →
      wp Γ Q X (denote Val Cont (mkUnrollChain (stripJnzTrue body) (.bits w) u)
        (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], JUnr⟩ :: ⟨[.bits w], JLoop⟩ :: ls)) m') :
    wp Γ Q X (denote Val Cont (mkUnrollWrapper w isLt initArg bnd body u) vs
      (⟨[.bits w], JLoop⟩ :: ls)) m := by
  have huW : u < 2 ^ w := by rcases hwEq with rfl | rfl <;> omega
  dsimp only [mkUnrollWrapper, op2]
  rw [denote_let_eq, denoteArgs_pair_eq, hdInit, hdBnd, wp_let]; dsimp only [Op.wp]
  refine liftOp_cmp_args_wp hwEq (o := if isLt then .ult else .ule) (a := initA) (b := bndA) ?_
  let cInit := (if isLt then CmpOp.ult else CmpOp.ule).evalBits initA.val bndA.val
  rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]
  dsimp only; rw [wp_jnz, show (Arg.var cInit : Arg Val Ty.bool).val = cInit from rfl]
  have hInitSh1 : denoteArg (⟨Ty.bool, cInit⟩ :: vs) (tArgShift 1 initArg) = some initA := by
    simpa [tArgShift] using (denoteArg_shiftArgAbove (vsPre := []) [⟨Ty.bool, cInit⟩] vs
      initArg).trans hdInit
  have hBndSh1 : denoteArg (⟨Ty.bool, cInit⟩ :: vs) (tArgShift 1 bnd) = some bndA := by
    simpa [tArgShift] using (denoteArg_shiftArgAbove (vsPre := []) [⟨Ty.bool, cInit⟩] vs
      bnd).trans hdBnd
  constructor
  · intro hcTrue
    have hLeInit : initA.val.toNat ≤ bndA.val.toNat := by
      dsimp only [cInit] at hcTrue
      cases isLt <;> dsimp only [CmpOp.evalBits] at hcTrue
      · exact of_decide_eq_true (by unfold BitVec.ule at hcTrue; exact hcTrue)
      · exact Nat.le_of_lt (of_decide_eq_true (by unfold BitVec.ult at hcTrue; exact hcTrue))
    rw [denote_let_eq, denoteArgs_pair_eq, hBndSh1, hInitSh1, wp_let]; dsimp only [Op.wp]
    refine liftOp_sub_args_wp hwEq (a := bndA) (b := initA) ?_
    let rem0 := bndA.val - initA.val
    rw [pushTup_singleton (t := Ty.bits w), denote_let_eq, denoteArgs_pair_eq, denoteArg_var0]
    have hImmU0 : denoteArg (⟨.bits w, rem0⟩ :: ⟨Ty.bool, cInit⟩ :: vs)
        (.imm (BitVec.ofNat w u) : Arg K (.bits w)) = some (.imm (BitVec.ofNat w u)) := rfl
    rw [hImmU0, wp_let]; dsimp only [Op.wp]
    refine liftOp_cmp_args_wp hwEq (o := .uge) (a := (.var rem0 : Arg Val (.bits w)))
      (b := (.imm (BitVec.ofNat w u) : Arg Val (.bits w))) ?_
    rw [show (Arg.var rem0 : Arg Val (.bits w)).val = rem0 from rfl,
      show (Arg.imm (BitVec.ofNat w u) : Arg Val (.bits w)).val = BitVec.ofNat w u from rfl]
    let cRem := CmpOp.uge.evalBits rem0 (BitVec.ofNat w u)
    let vs3 : List ((t : Ty) × Val t) := [⟨Ty.bool, cRem⟩, ⟨.bits w, rem0⟩, ⟨Ty.bool, cInit⟩]
    rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]
    dsimp only; rw [wp_jnz, show (Arg.var cRem : Arg Val Ty.bool).val = cRem from rfl]
    have hInitSh3 : denoteArg (vs3 ++ vs) (tArgShift 3 initArg) = some initA := by
      simpa [tArgShift, vs3] using (denoteArg_shiftArgAbove (vsPre := []) vs3 vs
        initArg).trans hdInit
    have hBndSh3 : denoteArg (vs3 ++ vs) (tArgShift 3 bnd) = some bndA := by
      simpa [tArgShift, vs3] using (denoteArg_shiftArgAbove (vsPre := []) vs3 vs
        bnd).trans hdBnd
    constructor
    · intro hRemTrue
      have hRemGe : u ≤ bndA.val.toNat - initA.val.toNat := by
        have hc' : (BitVec.ofNat w u).toNat ≤ rem0.toNat := by
          dsimp only [cRem, CmpOp.evalBits] at hRemTrue
          exact of_decide_eq_true (by unfold BitVec.ule at hRemTrue; exact hRemTrue)
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW,
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hLeInit)] at hc'
      have huLeBnd : u ≤ bndA.val.toNat := by omega
      change wp Γ Q X (denote Val Cont _ (vs3 ++ vs) _) m
      rw [denote_let_eq, denoteArgs_pair_eq, hBndSh3]
      have hImmU3 : denoteArg (vs3 ++ vs) (.imm (BitVec.ofNat w u) : Arg K (.bits w)) =
          some (.imm (BitVec.ofNat w u)) := rfl
      rw [hImmU3, wp_let]; dsimp only [Op.wp]
      refine liftOp_sub_args_wp hwEq (a := bndA)
        (b := (.imm (BitVec.ofNat w u) : Arg Val (.bits w))) ?_
      rw [show (Arg.imm (BitVec.ofNat w u) : Arg Val (.bits w)).val = BitVec.ofNat w u from rfl]
      let lim := bndA.val - BitVec.ofNat w u
      have hLimNat : lim.toNat = bndA.val.toNat - u := by
        have hle : BitVec.ofNat w u ≤ bndA.val := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW]; exact huLeBnd
        rw [show lim = bndA.val - BitVec.ofNat w u from rfl, BitVec.toNat_sub_of_le hle,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW]
      let vs4 : List ((t : Ty) × Val t) := ⟨.bits w, lim⟩ :: vs3
      rw [pushTup_singleton (t := Ty.bits w)]
      change wp Γ Q X (denote Val Cont _ (vs4 ++ vs) _) m
      rw [denote_group_eq]
      let wb : TFlat rs :=
        .let_ (op2 (.cmp .ule (.bits w) .bool rfl) (.var 0) (.var 1))
          (.jnz (.var 0)
            (.let_ (op1 (.copy (.bits w)) (.var 1))
              (shiftTFlat 1 6 (mkUnrollChain (stripJnzTrue body) (.bits w) u)))
            (.jump (ts := [.bits w]) 1 (.var 1, ())))
      have hEqGroup :
          Expr.group (sig := [[.bits w]])
            (fun Js => denoteB Val Cont (.cons (ts := [.bits w]) wb .nil) (vs4 ++ vs)
              (pushTup Js (⟨[.bits w], JLoop⟩ :: ls)))
            (fun Js => denote Val Cont (.jump (ts := [.bits w]) 0 (tArgShift 4 initArg, ()))
              (vs4 ++ vs) (pushTup Js (⟨[.bits w], JLoop⟩ :: ls))) =
          Expr.group (sig := [[.bits w]])
            (fun Js : Tup Cont [[.bits w]] => Blocks.cons
              (fun xs => denote Val Cont wb (pushTup xs (vs4 ++ vs))
                (⟨[.bits w], Js.fst⟩ :: ⟨[.bits w], JLoop⟩ :: ls))
              Blocks.nil)
            (fun Js => denote Val Cont (.jump (ts := [.bits w]) 0 (tArgShift 4 initArg, ()))
              (vs4 ++ vs) (⟨[.bits w], Js.fst⟩ :: ⟨[.bits w], JLoop⟩ :: ls)) := by
        congr 1 <;> funext Js <;> rcases Js with ⟨jw, ⟨⟩⟩ <;>
          · dsimp only [pushTup]; try rw [denoteB_cons_eq, denoteB_nil_eq]; rfl
      dsimp only [wb, op2] at hEqGroup ⊢; rw [hEqGroup]
      let Inv : Nat → Tup Val [.bits w] → Mem 64 → Prop := fun n xs m' =>
        xs.fst.toNat ≤ bndA.val.toNat ∧ n = bndA.val.toNat - xs.fst.toNat ∧ JLoop xs m'
      refine wp_loop
        (fun JUnr xs => denote Val Cont wb (pushTup xs (vs4 ++ vs))
          (⟨[.bits w], JUnr⟩ :: ⟨[.bits w], JLoop⟩ :: ls))
        (fun JUnr => denote Val Cont (.jump (ts := [.bits w]) 0 (tArgShift 4 initArg, ()))
          (vs4 ++ vs) (⟨[.bits w], JUnr⟩ :: ⟨[.bits w], JLoop⟩ :: ls))
        Inv ?_ ?_
      · intro JUnr n xs m' ih ⟨hLe, hn, hJL⟩
        rcases xs with ⟨i', ⟨⟩⟩
        dsimp only at hLe hn hJL; subst hn
        dsimp only [wb, op2]
        rw [denote_let_eq, denoteArgs_pair_eq, pushTup_singleton]
        have hV1Lim : denoteArg (⟨.bits w, i'⟩ :: (vs4 ++ vs)) (.var 1 : Arg K (.bits w)) =
            some (.var lim) := by
          dsimp only [vs4, List.cons_append, denoteArg, lookupV, listGet?]
          rw [PassFlatKit.castTy_self]
        rw [denoteArg_var0, hV1Lim, wp_let]; dsimp only [Op.wp]
        refine liftOp_cmp_args_wp hwEq (o := .ule) (a := (.var i' : Arg Val (.bits w)))
          (b := (.var lim : Arg Val (.bits w))) ?_
        rw [show (Arg.var i' : Arg Val (.bits w)).val = i' from rfl,
          show (Arg.var lim : Arg Val (.bits w)).val = lim from rfl]
        let cU := CmpOp.ule.evalBits i' lim
        let vs6 : List ((t : Ty) × Val t) := ⟨Ty.bool, cU⟩ :: ⟨.bits w, i'⟩ :: vs4
        rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq]
        have hVs6 : (⟨Ty.bool, cU⟩ :: ⟨.bits w, i'⟩ :: (vs4 ++ vs)) = vs6 ++ vs := rfl
        rw [hVs6]; dsimp only [vs6, List.cons_append]; rw [denoteArg_var0]; dsimp only; rw [wp_jnz]
        rw [show (Arg.var cU : Arg Val Ty.bool).val = cU from rfl]
        have hV1I : denoteArg (vs6 ++ vs) (.var 1 : Arg K (.bits w)) = some (.var i') := by
          dsimp only [vs6, vs4, vs3, List.cons_append, denoteArg, lookupV, listGet?]
          rw [PassFlatKit.castTy_self]
        constructor
        · intro hcLim
          have hiLeLim : i'.toNat ≤ lim.toNat := by
            dsimp only [cU, CmpOp.evalBits] at hcLim
            exact of_decide_eq_true (by unfold BitVec.ule at hcLim; exact hcLim)
          dsimp only [op1]; rw [denote_let_eq, denoteArgs_singleton_eq]
          dsimp only [vs6, List.cons_append] at hV1I
          rw [hV1I, wp_let]; dsimp only [Op.wp]; rw [OpCode.wp_copy]
          dsimp only [vals, Arg.val, pushTup]
          have hSh := denote_shiftTFlat Val Cont (mkUnrollChain (stripJnzTrue body) (.bits w) u)
            [⟨.bits w, i'⟩] vs6 vs (⟨[.bits w], JUnr⟩ :: ⟨[.bits w], JLoop⟩ :: ls)
          rw [List.length_singleton] at hSh
          have hLen6 : vs6.length = 6 := rfl
          dsimp only [vs6, List.cons_append, List.nil_append] at hSh
          rw [← hLen6, hSh]
          exact hChainWp JUnr i' m' (by omega) hJL (fun iEnd mEnd hLt hEndLe hJEnd =>
            ih (bndA.val.toNat - iEnd.toNat) (iEnd, ()) mEnd (by omega) ⟨hEndLe, rfl, hJEnd⟩)
        · intro _
          dsimp only [vs6, List.cons_append] at hV1I
          rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_1, hV1I]
          dsimp only; rw [wp_jump]; exact hJL
      · intro JUnr hInv
        have hInitSh4 : denoteArg (vs4 ++ vs) (tArgShift 4 initArg) = some initA := by
          simpa [tArgShift, vs4, vs3] using (denoteArg_shiftArgAbove (vsPre := []) vs4 vs
            initArg).trans hdInit
        rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hInitSh4]
        dsimp only; rw [wp_jump]
        exact hInv (bndA.val.toNat - initA.val.toNat) (initA.val, ()) m ⟨hLeInit, rfl, hJInit⟩
    · intro _
      change wp Γ Q X (denote Val Cont _ (vs3 ++ vs) _) m
      rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hInitSh3]
      dsimp only; rw [wp_jump]; exact hJInit
  · intro _
    rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hInitSh1]
    dsimp only; rw [wp_jump]; exact hJInit

private theorem unrollCountedSingle_wp_case {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) {w : Nat} (hwEq : w = 32 ∨ w = 64)
    {initArg bnd : Arg K (.bits w)} {isLt : Bool} {u : Nat}
    (hu2 : 2 ≤ u) (hu4 : u ≤ 4) {body : TFlat rs} {m : Mem 64}
    (hwf2 : TFlat.wfCheck (rs := rs) GOuter (pushTypes [[.bits w]] DOuter)
      (.jump (rs := rs) (ts := [.bits w]) 0 (initArg, ())) = true)
    (hBndWf : checkArg GOuter (.bits w) bnd = true)
    (hChainWp : ∀ {JLoop JUnr : Cont [.bits w]} {bndA : Arg Val (.bits w)},
      denoteArg vs bnd = some bndA →
      (∀ i' m', JLoop (i', ()) m' →
        wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs)
          (⟨[.bits w], JLoop⟩ :: ls)) m') →
      ∀ (i' : BitVec w) (m' : Mem 64),
        i'.toNat + u ≤ bndA.val.toNat → JLoop (i', ()) m' →
        (∀ (iEnd : BitVec w) (mEnd : Mem 64),
          i'.toNat < iEnd.toNat → iEnd.toNat ≤ bndA.val.toNat →
          JLoop (iEnd, ()) mEnd → JUnr (iEnd, ()) mEnd) →
        wp Γ Q X (denote Val Cont (mkUnrollChain (stripJnzTrue body) (.bits w) u)
          (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], JUnr⟩ :: ⟨[.bits w], JLoop⟩ :: ls)) m')
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [[.bits w]]) (.cons body .nil)
        (.jump (ts := [.bits w]) 0 (initArg, ()))) vs ls) m) :
    wp Γ Q X (denote Val Cont
      (.group (sig := [[.bits w]]) (.cons body .nil)
        (mkUnrollWrapper w isLt initArg bnd body u)) vs ls) m := by
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf2
  have hInitWf : checkArg GOuter (.bits w) initArg = true := by
    simpa [pushTypes, checkArgs] using hwf2.2
  obtain ⟨initA, hdInit⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hInitWf)
  obtain ⟨bndA, hdBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hBndWf)
  let bodies : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] := fun Js =>
    denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs (pushTup Js ls)
  have hWfB (Js₁ Js₂ : Tup Cont [[.bits w]]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls) (bodies Js₁) (bodies Js₂) :=
    denoteB_wf (.cons (ts := [.bits w]) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp ⊢
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := [.bits w]) 0 (initArg, ())) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
    at hwp
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (mkUnrollWrapper w isLt initArg bnd body u)
      hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
  let JLoop : Cont [.bits w] := (lfp Γ Q X bodies).fst
  have hPushJs : pushTup (lfp Γ Q X bodies) ls = ⟨[.bits w], JLoop⟩ :: ls := by
    cases hEq : lfp Γ Q X bodies with | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  have hJInit : JLoop (initA.val, ()) m := by
    rw [hPushJs, denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hdInit] at hwp
    simpa [wp_jump, vals, Arg.val] using hwp
  have hStepLoop : ∀ (i' : Val (.bits w)) (m' : Mem 64), JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], JLoop⟩ :: ls)) m' := by
    intro i' m' hJi
    have hUnr := lfp_unroll_single hG hD hWfB (i', ()) m' hJi
    change wp Γ Q X ((denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs
      (pushTup (lfp Γ Q X bodies) ls)).get Member.here (i', ())) m' at hUnr
    rw [hPushJs, denoteB_cons_eq] at hUnr; exact hUnr
  rw [hPushJs]
  refine unrollCountedSingle_wp_core hwEq hu2 hu4 hdInit hdBnd hJInit ?_
  intro JUnr i' m' hSum hJL hDone
  exact hChainWp hdBnd hStepLoop i' m' hSum hJL hDone

public theorem unrollCountedSingle_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) (_hCtxL : CtxTypes DOuter ls)
    {unrollN : Nat} {body k res : TFlat rs} {m : Mem 64}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollCountedSingle unrollN ts0 body k = some res)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  obtain ⟨_, _, _, _, _, hu2, hu4, hCase⟩ := unrollCountedSingle_eq_some hu
  have hEmpty : SymExtEnvWf GOuter [] #[] := ⟨rfl, fun _ h => by cases h⟩
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  let u :=
    if hasStore (stripJnzTrue body) && zpSize (stripJnzTrue body) ≤ 36 then min unrollN 4
    else min unrollN 2
  let k' := u - 1
  have hkEq : k' + 1 = u := by dsimp only [k', u]; omega
  rcases hCase with ⟨initArg, bnd, isLt, rfl, rfl, hm, rfl⟩ |
      ⟨initArg, bnd, isLt, rfl, rfl, hm, rfl⟩
  · refine unrollCountedSingle_wp_case hCtxV (Or.inl rfl) hu2 hu4 hwf.2 ?_ ?_ hwp
    · exact (matchCountedBody_wf (GOuter := GOuter) (D := [[i32]] ++ DOuter)
        (is32 := true) body hEmpty hwf.1 hm).2
    · intro JLoop JUnr bndA hdBnd hStepLoop i' m' hSum hJL hDone
      change wp Γ Q X (denote Val Cont (mkUnrollChain (stripJnzTrue body) i32 u) _ _) m'
      rw [← hkEq]
      exact mkUnrollChain_succ_wp hm hdBnd hStepLoop hDone k' i' m' (Nat.le_refl _)
        (by dsimp only [bvToNatW]; rw [hkEq]; exact hSum) hJL
  · refine unrollCountedSingle_wp_case hCtxV (Or.inr rfl) hu2 hu4 hwf.2 ?_ ?_ hwp
    · exact (matchCountedBody_wf (GOuter := GOuter) (D := [[i64]] ++ DOuter)
        (is32 := false) body hEmpty hwf.1 hm).2
    · intro JLoop JUnr bndA hdBnd hStepLoop i' m' hSum hJL hDone
      change wp Γ Q X (denote Val Cont (mkUnrollChain (stripJnzTrue body) i64 u) _ _) m'
      rw [← hkEq]
      exact mkUnrollChain_succ_wp hm hdBnd hStepLoop hDone k' i' m' (Nat.le_refl _)
        (by dsimp only [bvToNatW]; rw [hkEq]; exact hSum) hJL

private theorem callsOk_letBindTup {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {cont : TFlat rs} (hCont : PassFlatKit.callsOkTF allowed exits cont) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (d : Nat) →
    PassFlatKit.callsOkTF allowed exits (letBindTup args d cont)
  | [], (), _ => hCont
  | _ :: _, (_, rest), d => by
    dsimp only [letBindTup]; simp only [PassFlatKit.callsOkTF_let]
    exact callsOk_letBindTup hCont rest (d + 1)

mutual
private theorem callsOk_inlineJumpTarget {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    (hNext : PassFlatKit.callsOkTF allowed exits nextBody) : (targetL d : Nat) → (tf : TFlat rs) →
    PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (inlineJumpTarget nextBody ivTy targetL d tf)
  | targetL, d, .let_ (ts := ts) _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_inlineJumpTarget nextBody ivTy hNext targetL (d + ts.length) k h
  | targetL, d, .load _ _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_load] at h ⊢
    exact callsOk_inlineJumpTarget nextBody ivTy hNext targetL (d + 1) k h
  | targetL, d, .store _ _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_store] at h ⊢
    exact callsOk_inlineJumpTarget nextBody ivTy hNext targetL d k h
  | targetL, d, .call _ bs _ k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, callsOk_inlineJumpTarget nextBody ivTy hNext targetL (d + bs.length) k h.2⟩
  | targetL, d, .jnz _ t e, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨callsOk_inlineJumpTarget nextBody ivTy hNext targetL d t h.1,
      callsOk_inlineJumpTarget nextBody ivTy hNext targetL d e h.2⟩
  | targetL, d, .jump _ _, h => by
    dsimp only [inlineJumpTarget]; split
    · split
      · exact callsOk_letBindTup
          (callsOk_shiftTFlat 1 (d + 1) _ (callsOk_shiftLabelsTFlat 0 targetL nextBody hNext))
          _ 0
      · exact h
    · exact h
  | _, _, .ret _, h | _, _, .exit _ _, h | _, _, .hlt, h => h
  | targetL, d, .group (sig := sig) bs k, h => by
    dsimp only [inlineJumpTarget]; simp only [PassFlatKit.callsOkTF_group] at h ⊢
    exact callsOkB_inlineJumpTargetB nextBody ivTy hNext (targetL + sig.length) d bs h.1 |>
      fun h1 => ⟨h1, callsOk_inlineJumpTarget nextBody ivTy hNext (targetL + sig.length) d k h.2⟩

private theorem callsOkB_inlineJumpTargetB {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nextBody : TFlat rs) (ivTy : Ty)
    (hNext : PassFlatKit.callsOkTF allowed exits nextBody) :
    (targetL d : Nat) → {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    PassFlatKit.callsOkBs allowed exits bs →
    PassFlatKit.callsOkBs allowed exits (inlineJumpTargetB nextBody ivTy targetL d bs)
  | _, _, _, .nil, _ => trivial
  | targetL, d, _, .cons (ts := ts) b bs, h => by
    dsimp only [inlineJumpTargetB]; simp only [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨callsOk_inlineJumpTarget nextBody ivTy hNext targetL (d + ts.length) b h.1,
      callsOkB_inlineJumpTargetB nextBody ivTy hNext targetL d bs h.2⟩
end

private theorem callsOk_mkUnrollChain {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (stepBody : TFlat rs) (ivTy : Ty)
    (hStep : PassFlatKit.callsOkTF allowed exits stepBody) :
    ∀ u : Nat, PassFlatKit.callsOkTF allowed exits (mkUnrollChain stepBody ivTy u)
  | 0 => by simp [mkUnrollChain]
  | u + 1 =>
    callsOk_inlineJumpTarget (mkUnrollChain stepBody ivTy u) ivTy
      (callsOk_mkUnrollChain stepBody ivTy hStep u) 0 0 stepBody hStep

public theorem unrollCountedSingle_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs ts0 : List Ty} {unrollN : Nat} {body k res : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hu : unrollCountedSingle unrollN ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  obtain ⟨_, _, _, _, _, _, _, hCase⟩ := unrollCountedSingle_eq_some hu
  have hStep := callsOk_stripJnzTrue body hb
  have hWrap : ∀ (w : Nat) (isLt : Bool) (initArg bnd : Arg K (.bits w)) (u : Nat),
      PassFlatKit.callsOkTF allowed exits
        (mkUnrollWrapper (rs := rs) w isLt initArg bnd body u) := by
    intro w isLt _ _ u; dsimp only [mkUnrollWrapper]
    simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
      PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz, PassFlatKit.callsOkTF_jump, and_true]
    exact callsOk_shiftTFlat 1 6 _ (callsOk_mkUnrollChain _ (.bits w) hStep u)
  rcases hCase with ⟨initArg, bnd, isLt, rfl, rfl, _, rfl⟩ |
      ⟨initArg, bnd, isLt, rfl, rfl, _, rfl⟩ <;> simp [hb, hWrap]

private theorem mkConstUnrollChain_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {body : TFlat rs} {isLt : Bool}
    {bndVal : Val (IvTy is32)} {JLoop : Cont [IvTy is32]}
    (hm : matchCountedBody is32 #[] body = some (mkFBTy is32 isLt (.imm bndVal)))
    (hFlsJ0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hNoWrap : isLt = false → bvToNatW bndVal + 1 < 2 ^ (if is32 then 32 else 64))
    (hStepLoop : ∀ (i' : Val (IvTy is32)) (m' : Mem 64),
      JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont body
        (⟨IvTy is32, i'⟩ :: vsOuter)
        (⟨[IvTy is32], JLoop⟩ :: lsOuter)) m') :
    ∀ (k : Nat) (iCur : Val (IvTy is32)) (mCur : Mem 64),
      (if isLt then bvToNatW iCur + k = bvToNatW bndVal
       else bvToNatW iCur + k = bvToNatW bndVal + 1) →
      JLoop (iCur, ()) mCur →
      wp Γ Q X (denote Val Cont
        (mkConstUnrollChain (stripJnzTrue body)
          (unshiftLabelsTFlat 0 (stripJnzFalse body)) (IvTy is32) k)
        (⟨IvTy is32, iCur⟩ :: vsOuter) lsOuter) mCur
  | 0, iCur, mCur, hEq, hJC => by
    dsimp only [mkConstUnrollChain]
    have hCmpFalse : ¬ cmpBoundOk is32 isLt iCur bndVal := by
      cases is32 with
      | true =>
        dsimp only [bvToNatW, cmpBoundOk] at hEq ⊢; cases isLt <;> simp only [↓reduceIte,
          Bool.false_eq_true] at hEq ⊢
        · have hLt : bndVal.toNat < iCur.toNat := by omega
          exact fun h => absurd (BitVec.le_def.mp (of_decide_eq_true h)) (by omega)
        · have hLe : bndVal.toNat ≤ iCur.toNat := by omega
          exact fun h => absurd (BitVec.lt_def.mp (of_decide_eq_true h)) (by omega)
      | false =>
        dsimp only [bvToNatW, cmpBoundOk] at hEq ⊢; cases isLt <;> simp only [↓reduceIte,
          Bool.false_eq_true] at hEq ⊢
        · have hLt : bndVal.toNat < iCur.toNat := by omega
          exact fun h => absurd (BitVec.le_def.mp (of_decide_eq_true h)) (by omega)
        · have hLe : bndVal.toNat ≤ iCur.toNat := by omega
          exact fun h => absurd (BitVec.lt_def.mp (of_decide_eq_true h)) (by omega)
    have hBnd : denoteArg vsOuter (.imm bndVal : Arg K (IvTy is32)) = some (.imm bndVal) := rfl
    have hFlsWp := stripJnzFalse_wp (ls := ⟨[IvTy is32], JLoop⟩ :: lsOuter)
      rfl hBnd hCmpFalse body symExtEnvMatch_empty hm (hStepLoop iCur mCur hJC)
    have hUn := denote_unshiftLabelsTFlat Val Cont JLoop (stripJnzFalse body)
      (⟨IvTy is32, iCur⟩ :: vsOuter) [] lsOuter hFlsJ0
    rw [List.length_nil, List.nil_append, List.nil_append] at hUn
    rw [hUn]; exact hFlsWp
  | k + 1, iCur, mCur, hEq, hJC => by
    have hCmp : cmpBoundOk is32 isLt iCur bndVal := by
      cases is32 with
      | true =>
        dsimp only [bvToNatW, cmpBoundOk] at hEq ⊢; cases isLt <;> simp only [↓reduceIte,
          Bool.false_eq_true] at hEq ⊢
        · have hLe : iCur.toNat ≤ bndVal.toNat := by omega
          exact decide_eq_true (BitVec.le_def.mpr hLe)
        · have hLt : iCur.toNat < bndVal.toNat := by omega
          exact decide_eq_true (BitVec.lt_def.mpr hLt)
      | false =>
        dsimp only [bvToNatW, cmpBoundOk] at hEq ⊢; cases isLt <;> simp only [↓reduceIte,
          Bool.false_eq_true] at hEq ⊢
        · have hLe : iCur.toNat ≤ bndVal.toNat := by omega
          exact decide_eq_true (BitVec.le_def.mpr hLe)
        · have hLt : iCur.toNat < bndVal.toNat := by omega
          exact decide_eq_true (BitVec.lt_def.mpr hLt)
    have hBnd : denoteArg vsOuter (.imm bndVal : Arg K (IvTy is32)) = some (.imm bndVal) := rfl
    have hSrc := stripJnzTrue_wp (ls := ⟨[IvTy is32], JLoop⟩ :: lsOuter)
      rfl hBnd hCmp body symExtEnvMatch_empty hm (hStepLoop iCur mCur hJC)
    have hArm := matchCountedBody_checkTrueArm body hm
    have hSLt : bvToNatW iCur + 1 < 2 ^ (if is32 then 32 else 64) := by
      cases isLt with
      | true =>
        simp only [ite_true] at hEq
        exact Nat.lt_of_le_of_lt (by omega) (bvToNatW_lt bndVal)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hEq
        have hNW := hNoWrap rfl
        omega
    have hNextInc : bvToNatW (incLoopVal is32 iCur) = bvToNatW iCur + 1 := by
      cases is32 with
      | true =>
        dsimp only [incLoopVal, bvToNatW] at hSLt ⊢
        simp only [ite_true] at hSLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show 1 < 2 ^ 32 by decide), Nat.mod_eq_of_lt hSLt]
      | false =>
        dsimp only [incLoopVal, bvToNatW] at hSLt ⊢
        simp only [Bool.false_eq_true, ite_false] at hSLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide), Nat.mod_eq_of_lt hSLt]
    have hEqNext : (if isLt then bvToNatW (incLoopVal is32 iCur) + k = bvToNatW bndVal
        else bvToNatW (incLoopVal is32 iCur) + k = bvToNatW bndVal + 1) := by
      cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEq ⊢ <;> omega
    have hNextSpec : ∀ m', JLoop (incLoopVal is32 iCur, ()) m' →
        wp Γ Q X (denote Val Cont
          (mkConstUnrollChain (stripJnzTrue body)
            (unshiftLabelsTFlat 0 (stripJnzFalse body)) (IvTy is32) k)
          (⟨IvTy is32, incLoopVal is32 iCur⟩ :: vsOuter) lsOuter) m' :=
      fun m' hJN => mkConstUnrollChain_wp hm hFlsJ0 hNoWrap hStepLoop k
        (incLoopVal is32 iCur) m' hEqNext hJN
    have hRes := checkTrueArmCounted_wp hNextSpec (stripJnzTrue body) [] hArm
      symExtEnvMatch_empty hSrc
    simpa [mkConstUnrollChain] using hRes

private theorem constUnrollSingle_wp_case {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {is32 : Bool} {initArg : Arg K (IvTy is32)} {initA : Arg Val (IvTy is32)}
    {initVal bndVal : Val (IvTy is32)} {isLt : Bool} {trip : Nat} {body : TFlat rs} {m : Mem 64}
    (hFlsJ0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hm : matchCountedBody is32 #[] body = some (mkFBTy is32 isLt (.imm bndVal)))
    (hdInit : denoteArg vs initArg = some initA) (hInitVal : initA.val = initVal)
    (hTrip : constTripCount? (if is32 then 32 else 64) isLt
      (by cases is32 <;> exact initVal) (by cases is32 <;> exact bndVal) = some trip)
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [[IvTy is32]]) (.cons body .nil)
        (.jump (ts := [IvTy is32]) 0 (initArg, ()))) vs ls) m) :
    wp Γ Q X (denote Val Cont
      (letBindTup (ts := [IvTy is32]) (.imm initVal, ()) 0
        (mkConstUnrollChain (stripJnzTrue body)
          (unshiftLabelsTFlat 0 (stripJnzFalse body)) (IvTy is32) trip)) vs ls) m := by
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  let bodies : Tup Cont [[IvTy is32]] → Blocks Val Cont rs [[IvTy is32]] := fun Js =>
    denoteB Val Cont (.cons (ts := [IvTy is32]) body .nil) vs (pushTup Js ls)
  have hWfB (Js₁ Js₂ : Tup Cont [[IvTy is32]]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls) (bodies Js₁) (bodies Js₂) :=
    denoteB_wf (.cons (ts := [IvTy is32]) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := [IvTy is32]) 0 (initArg, ()))
      hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))] at hwp
  let JLoop : Cont [IvTy is32] := (lfp Γ Q X bodies).fst
  have hPushJs : pushTup (lfp Γ Q X bodies) ls = ⟨[IvTy is32], JLoop⟩ :: ls := by
    cases hEq : lfp Γ Q X bodies with | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  have hJInit : JLoop (initVal, ()) m := by
    rw [hPushJs, denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hdInit] at hwp
    simpa [wp_jump, vals, hInitVal] using hwp
  have hStepLoop : ∀ (i' : Val (IvTy is32)) (m' : Mem 64), JLoop (i', ()) m' →
      wp Γ Q X (denote Val Cont body (⟨IvTy is32, i'⟩ :: vs) (⟨[IvTy is32], JLoop⟩ :: ls)) m' := by
    intro i' m' hJi
    have hUnr := lfp_unroll_single hG hD hWfB (i', ()) m' hJi
    change wp Γ Q X ((denoteB Val Cont (.cons (ts := [IvTy is32]) body .nil) vs
      (pushTup (lfp Γ Q X bodies) ls)).get Member.here (i', ())) m' at hUnr
    rw [hPushJs, denoteB_cons_eq] at hUnr; exact hUnr
  have hTripSpec :
      (isLt = false → bvToNatW bndVal + 1 < 2 ^ (if is32 then 32 else 64)) ∧
      (if isLt then bvToNatW initVal + trip = bvToNatW bndVal
       else bvToNatW initVal + trip = bvToNatW bndVal + 1) := by
    dsimp only [constTripCount?] at hTrip
    cases is32 <;> cases isLt <;> simp only [bvToNatW, Bool.false_eq_true, ↓reduceIte] at hTrip ⊢
    · split at hTrip
      · rename_i h; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
        cases hTrip; exact ⟨fun _ => h.2, by omega⟩
      · cases hTrip
    · split at hTrip
      · cases hTrip; exact ⟨fun _ => by contradiction, by omega⟩
      · cases hTrip
    · split at hTrip
      · rename_i h; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
        cases hTrip; exact ⟨fun _ => h.2, by omega⟩
      · cases hTrip
    · split at hTrip
      · cases hTrip; exact ⟨fun _ => by contradiction, by omega⟩
      · cases hTrip
  have hChainWp := mkConstUnrollChain_wp hm hFlsJ0 hTripSpec.1 hStepLoop
    trip initVal m hTripSpec.2 hJInit
  refine denote_letBindTup_wp (ts := [IvTy is32]) (.imm initVal, ()) [] vs ls _ m
    (valArgs := (.imm initVal, ())) (by rw [denoteArgs_singleton_eq]; rfl) ?_
  simpa [vals, pushTup] using hChainWp

public theorem constUnrollSingle_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {cfg : ZeroPeelConfig} {constEnv : ConstEnv} {body k res : TFlat rs} {m : Mem 64}
    (hConst : ∀ {t : Ty} (a : Arg K t) (v : Val t),
      resolveConstVal constEnv a = some v → ∃ a', denoteArg vs a = some a' ∧ a'.val = v)
    (hc : constUnrollSingle cfg constEnv ts0 body k = some res)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  obtain ⟨_, hFlsJ0, hCase⟩ := constUnrollSingle_eq_some hc
  rcases hCase with ⟨initArg, initVal, bndVal, isLt, trip, rfl, rfl, hRes, hm, hTrip, _, rfl⟩ |
      ⟨initArg, initVal, bndVal, isLt, trip, rfl, rfl, hRes, hm, hTrip, _, rfl⟩
  · obtain ⟨initA, hdInit, hIV⟩ := hConst initArg initVal hRes
    exact constUnrollSingle_wp_case (is32 := true) hFlsJ0 hm hdInit hIV hTrip hwp
  · obtain ⟨initA, hdInit, hIV⟩ := hConst initArg initVal hRes
    exact constUnrollSingle_wp_case (is32 := false) hFlsJ0 hm hdInit hIV hTrip hwp

private theorem callsOk_mkConstUnrollChain {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (stepBody exitBody : TFlat rs) (ivTy : Ty)
    (hStep : PassFlatKit.callsOkTF allowed exits stepBody)
    (hExit : PassFlatKit.callsOkTF allowed exits exitBody) :
    ∀ u : Nat, PassFlatKit.callsOkTF allowed exits (mkConstUnrollChain stepBody exitBody ivTy u)
  | 0 => hExit
  | u + 1 =>
    callsOk_inlineJumpTarget (mkConstUnrollChain stepBody exitBody ivTy u) ivTy
      (callsOk_mkConstUnrollChain stepBody exitBody ivTy hStep hExit u) 0 0 stepBody hStep

public theorem constUnrollSingle_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs ts0 : List Ty} {cfg : ZeroPeelConfig} {constEnv : ConstEnv} {body k res : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hc : constUnrollSingle cfg constEnv ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  obtain ⟨_, _, hCase⟩ := constUnrollSingle_eq_some hc
  have hStep := callsOk_stripJnzTrue body hb
  have hExit := callsOk_unshiftLabelsTFlat 0 (stripJnzFalse body) (callsOk_stripJnzFalse body hb)
  rcases hCase with ⟨_, initVal, _, _, trip, rfl, rfl, _, _, _, _, rfl⟩ |
      ⟨_, initVal, _, _, trip, rfl, rfl, _, _, _, _, rfl⟩
  · exact callsOk_letBindTup (callsOk_mkConstUnrollChain _ _ i32 hStep hExit trip)
      (ts := [i32]) (.imm initVal, ()) 0
  · exact callsOk_letBindTup (callsOk_mkConstUnrollChain _ _ i64 hStep hExit trip)
      (ts := [i64]) (.imm initVal, ()) 0

end ZeroPeel

end LeanQbe.T
