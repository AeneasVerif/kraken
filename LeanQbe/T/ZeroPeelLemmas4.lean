module

public import LeanQbe.T.ZeroPeelLemmas4a
public import LeanQbe.T.ZeroPeelUnroll2Lemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import Kraken.Mem

/-!
# Helper Lemmas for `LeanQbe.T.ZeroPeel` (Part 4: Counted, Constant-Trip, & Single-Fill WF)

Exports `unrollCountedSingle_wf`, `unrollCountedSingle_wp`, `unrollCountedSingle_callsOk`,
`constUnrollSingle_wf`, `constUnrollSingle_wp`, `constUnrollSingle_callsOk`,
`argToSym64_var`, `matchFillBody_wf_empty`, `widenFillSingle_eq_some`,
`wfCheck_widenFillSingle`, and `matchFillBody_checkTrueArm_empty`.
-/

set_option autoImplicit false
namespace LeanQbe.T
open Std Std.ExtHashMap
namespace ZeroPeel

open PassFlatKit (pushTup_singleton)

local macro "peel_w64" w:ident : tactic =>
  `(tactic|
    rcases ($w) with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)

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
    by_cases hcj : (countJumpTarget 0 t == 1 && checkTrueArmCounted is32 env 0 t) = true
    · rw [ite_eq_left hcj] at hm
      have hcb : SymExtOuterOk GOuter (argToSym is32 env c) := argToSym_wf hwf htf.1.1
      cases hc : argToSym is32 env c <;> rw [hc] at hm hcb <;> dsimp only at hm <;>
        first
        | cases hm
        | (cases is32 <;> cases hm <;> exact ⟨rfl, hcb⟩)
    · rw [ite_eq_right hcj] at hm; cases hm
  | .roAddr _ _, _, _, _, _, hm | .fnAddr _ _, _, _, _, _, hm
  | .load _ _ _, _, _, _, _, hm | .store _ _ _, _, _, _, _, hm
  | .call _ _ _ _ _, _, _, _, _, hm | .callInd _ _ _ _, _, _, _, _, hm
  | .jump _ _, _, _, _, _, hm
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
    by_cases hc : (countJumpTarget 0 t == 1 && checkTrueArmCounted is32 env 0 t) = true
    · rw [Bool.and_eq_true] at hc; exact hc.2
    · rw [ite_eq_right hc] at hm; cases hm
  | .roAddr _ _, _, hm | .fnAddr _ _, _, hm
  | .load _ _ _, _, hm | .store _ _ _, _, hm | .call _ _ _ _ _, _, hm | .callInd _ _ _ _, _, hm
  | .jump _ _, _, hm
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

public theorem unrollCountedSingle_eq_some {unrollN : Nat} {rs ts0 : List Ty}
    {body k res : TFlat rs}
    (hu : unrollCountedSingle unrollN ts0 body k = some res) :
    2 ≤ unrollN ∧ unrollN ≤ 64 ∧
    zpLoops (stripJnzTrue body) = 0 ∧
    zpJumps 0 (stripJnzFalse body) = 0 ∧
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
        res = mkUnrollWrapper 32 isLt initArg bnd body u) ∨
     (∃ (initArg bnd : Arg K i64) (isLt : Bool),
        ts0 = [i64] ∧ k = .jump (ts := [i64]) 0 (initArg, ()) ∧
        matchCountedBody false #[] body = some (.b64 isLt bnd) ∧
        res = mkUnrollWrapper 64 isLt initArg bnd body u) ∨
     ZeroPeelUnroll2.unrollCounted2Single unrollN (zpSize (stripJnzTrue body))
       (zpLoops (stripJnzTrue body)) (zpJnz (stripJnzTrue body))
       (zpJumps 0 (stripJnzFalse body)) (hasStore (stripJnzTrue body))
       (hasIndirectStore (stripJnzTrue body)) ts0 body k = some res) := by
  dsimp only [unrollCountedSingle] at hu
  by_cases h1 : (unrollN < 2 || unrollN > 64) = true
  · rw [ite_eq_left h1] at hu; cases hu
  · rw [ite_eq_right h1] at hu
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
    by_cases h2 : (zpLoops (stripJnzTrue body) > 0 || zpJnz (stripJnzTrue body) > 0 ||
        zpJumps 0 (stripJnzFalse body) > 0 ||
        (hasStore (stripJnzTrue body) && hasIndirectStore (stripJnzTrue body)) ||
        zpSize (stripJnzTrue body) >
          (if hasStore (stripJnzTrue body) then 64 else unrollPureMaxSize)) = true
    · rw [ite_eq_left h2] at hu; cases hu
    · rw [ite_eq_right h2] at hu
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h2
      let u :=
        if hasStore (stripJnzTrue body) && zpSize (stripJnzTrue body) ≤ 36 then min unrollN 4
        else min unrollN 2
      have hu2 : 2 ≤ u := by
        dsimp only [u]; cases hasStore (stripJnzTrue body) && zpSize (stripJnzTrue body) ≤ 36 <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hu4 : u ≤ 4 := by
        dsimp only [u]; cases hasStore (stripJnzTrue body) && zpSize (stripJnzTrue body) ≤ 36 <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hNot : ¬ (u < 2) := by omega
      change (if u < 2 then none else _) = some res at hu
      rw [ite_eq_right hNot] at hu
      have h64 : zpSize (stripJnzTrue body) ≤ 64 := by
        have h25 := h2.2
        cases hS : hasStore (stripJnzTrue body) <;>
          (rw [hS] at h25; dsimp only [unrollPureMaxSize] at h25; simp only [Bool.false_eq_true,
            ↓reduceIte] at h25; omega)
      refine ⟨h1.1, h1.2, by omega, by omega, h2.2, h64, hu2, hu4, ?_⟩
      have hu0 := singleJump0_elim_dflt hu; clear hu
      rcases hu0 with ⟨initArg, rfl, rfl, hu⟩ | ⟨initArg, rfl, rfl, hu⟩ | hu
      · cases hm : matchCountedBody true #[] body with
        | none => rw [hm] at hu; cases hu
        | some fb =>
          rw [hm] at hu
          cases fb with
          | b64 _ _ => cases hu
          | b32 isLt bnd =>
            cases hu; exact Or.inl ⟨initArg, bnd, isLt, rfl, rfl, rfl, rfl⟩
      · cases hm : matchCountedBody false #[] body with
        | none => rw [hm] at hu; cases hu
        | some fb =>
          rw [hm] at hu
          cases fb with
          | b32 _ _ => cases hu
          | b64 isLt bnd =>
            cases hu; exact Or.inr (Or.inl ⟨initArg, bnd, isLt, rfl, rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr hu)

private theorem wfCheck_mkUnrollWrapper {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {isLt : Bool} {initArg bnd : Arg K (.bits w)}
    {body : TFlat rs} {u : Nat}
    (hBody : body.wfCheck (pushTypes [.bits w] GOuter) ([.bits w] :: DOuter) = true)
    (hInitWf : checkArg GOuter (.bits w) initArg = true)
    (hBndWf : checkArg GOuter (.bits w) bnd = true)
    (hChainWf : (mkUnrollChain (stripJnzTrue body) (.bits w) u).wfCheck
      (.bits w :: GOuter) ([.bits w] :: [.bits w] :: [.bits w] :: DOuter) = true) :
    (mkUnrollWrapper w isLt initArg bnd body u).wfCheck GOuter DOuter = true := by
  dsimp only [mkUnrollWrapper]
  have hShiftArg : ∀ (GPre : List Ty) (a : Arg K (.bits w)),
      checkArg GOuter (.bits w) a = true →
      checkArg (GPre ++ GOuter) (.bits w) (tArgShift GPre.length a) = true := fun GPre a ha =>
    (wfCheck_tArgShift GPre GOuter a).trans ha
  have hJump : ∀ (j : Nat) (GPre : List Ty), j = 0 ∨ j = 1 →
      TFlat.wfCheck (rs := rs) (GPre ++ GOuter) ([.bits w] :: [.bits w] :: DOuter)
        (.jump (ts := [.bits w]) j (tArgShift GPre.length initArg, ())) = true :=
    fun j GPre hj => by
      rcases hj with rfl | rfl <;>
        · rw [wfCheck_jump_eq, Bool.and_eq_true]
          dsimp only [listGet?]
          cases listTyDecEq [.bits w] [.bits w] with
          | isFalse h => exact absurd rfl h
          | isTrue _ =>
            exact ⟨rfl, by
              dsimp only [checkArgs]; rw [Bool.and_true]; exact hShiftArg GPre initArg hInitWf⟩
  refine wfCheck_mkDoWhileTail hBody hBndWf ?_
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hInitWf, hBndWf⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, hJump 1 [.bool] (Or.inr rfl)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hShiftArg [.bool] bnd hBndWf, hShiftArg [.bool] initArg hInitWf⟩, ?_⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_bits_var0 (.bool :: GOuter) w, rfl⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, ?_⟩, hJump 0 [.bool, .bits w, .bool] (Or.inl rfl)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hShiftArg [.bool, .bits w, .bool] bnd hBndWf, rfl⟩, ?_⟩
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  let G4 : List Ty := [.bits w, .bool, .bits w, .bool] ++ GOuter
  let DWb : List (List Ty) := [.bits w] :: [.bits w] :: [.bits w] :: DOuter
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
        DWb (mkUnrollChain (stripJnzTrue body) (.bits w) u)
      rw [List.length_singleton] at hSh; exact hSh.trans hChainWf
    · rw [wfCheck_let_eq]; dsimp only [op2]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hBnd6 : checkArg ([.bool, .bits w] ++ G4) (.bits w) (tArgShift 6 bnd) = true := by
        change checkArg ([.bool, .bits w, .bits w, .bool, .bits w, .bool] ++ GOuter) (.bits w)
          (tArgShift ([.bool, .bits w, .bits w, .bool, .bits w, .bool] : List Ty).length bnd) =
            true
        exact (wfCheck_tArgShift [.bool, .bits w, .bits w, .bool, .bits w, .bool]
          GOuter bnd).trans hBndWf
      refine ⟨⟨hV1b, hBnd6⟩, ?_⟩
      rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hWJump : ∀ j, j = 1 ∨ j = 2 →
          (TFlat.jump (rs := rs) (ts := [.bits w]) j (.var 2, ())).wfCheck
            (.bool :: .bool :: .bits w :: G4) DWb = true := fun j hj => by
        rcases hj with rfl | rfl <;>
          · rw [wfCheck_jump_eq, Bool.and_eq_true]; dsimp only [DWb, listGet?]
            cases listTyDecEq [.bits w] [.bits w] with
            | isFalse h => exact absurd rfl h
            | isTrue _ =>
              exact ⟨rfl, by
                dsimp only [G4, checkArgs]; rw [Bool.and_true]
                exact checkArg_bits_var2 G4 .bool .bool w⟩
      refine ⟨⟨rfl, hWJump 1 (Or.inl rfl)⟩, hWJump 2 (Or.inr rfl)⟩
  · rw [wfCheck_jump_eq, Bool.and_eq_true]; dsimp only [pushTypes, listGet?]
    cases listTyDecEq [.bits w] [.bits w] with
    | isFalse h => exact absurd rfl h
    | isTrue _ =>
      refine ⟨rfl, ?_⟩
      dsimp only [checkArgs]; rw [Bool.and_true]
      change checkArg G4 (.bits w) (tArgShift ([.bits w, .bool, .bits w, .bool] : List Ty).length
        initArg) = true
      exact hShiftArg [.bits w, .bool, .bits w, .bool] initArg hInitWf

public theorem unrollCountedSingle_wf {unrollN : Nat} {rs ts0 : List Ty}
    {GOuter : List Ty} {DOuter : List (List Ty)} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollCountedSingle unrollN ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  obtain ⟨_, _, _, _, _, _, _, _, hCase⟩ := unrollCountedSingle_eq_some hu
  have hEmpty : SymExtEnvWf GOuter [] #[] := ⟨rfl, fun _ h => by cases h⟩
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  have checkCase : ∀ (is32 : Bool) (w : Nat) (hw : IvTy is32 = .bits w)
      (initArg bnd : Arg K (.bits w)) (isLt : Bool) (u : Nat),
      body.wfCheck (pushTypes [.bits w] GOuter) (pushTypes [[.bits w]] DOuter) = true →
      k = .jump (ts := [.bits w]) 0 (initArg, ()) →
      matchCountedBody is32 #[] body = some (mkFBTy is32 isLt (hw ▸ bnd)) →
      (mkUnrollWrapper w isLt initArg bnd body u).wfCheck GOuter DOuter = true := by
    intro is32 w hw initArg bnd isLt u hwf1 hkEq hm
    subst hkEq
    have hwf2 := hwf.2; rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf2
    have hInitWf : checkArg GOuter (.bits w) initArg = true := by
      have h2 := hwf2.2; dsimp only [pushTypes, checkArgs] at h2; rw [Bool.and_true] at h2; exact h2
    have hBndWf : checkArg GOuter (.bits w) bnd = true := by
      have hmWf := matchCountedBody_wf (GOuter := GOuter) (D := [[IvTy is32]] ++ DOuter)
        (is32 := is32) body hEmpty (by cases is32 <;> cases hw <;> exact hwf1) hm
      cases is32 <;> cases hw <;> exact hmWf.2
    let step := stripJnzTrue body
    have hStep0 : step.wfCheck (.bits w :: GOuter) ([.bits w] :: DOuter) = true :=
      wfCheck_stripJnzTrue body _ _ (by cases is32 <;> cases hw <;> exact hwf1)
    have hStep1 :
        step.wfCheck (.bits w :: GOuter) ([.bits w] :: [.bits w] :: [.bits w] :: DOuter) =
          true := by
      have hArm := matchCountedBody_checkTrueArm body hm
      have h := wfCheck_checkTrueArmCounted (GOuter := GOuter) (is32 := is32) step
        (GLocal := []) (DPre := []) (DMid := [[IvTy is32], [IvTy is32]]) (DPost := DOuter) hArm
        (by cases is32 <;> cases hw <;> exact hStep0)
      cases is32 <;> cases hw <;> exact h
    exact wfCheck_mkUnrollWrapper hwf1 hInitWf hBndWf
      (wfCheck_mkUnrollChain step (.bits w) hStep1 u)
  rcases hCase with ⟨initArg, bnd, isLt, rfl, rfl, hm, rfl⟩ |
      ⟨initArg, bnd, isLt, rfl, rfl, hm, rfl⟩ | hu2
  · exact checkCase true 32 rfl initArg bnd isLt _ hwf.1 rfl hm
  · exact checkCase false 64 rfl initArg bnd isLt _ hwf.1 rfl hm
  · exact ZeroPeelUnroll2.unrollCounted2Single_wf
      (by
        rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true]
        exact hwf) hu2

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
  by_cases hCfg : (cfg.unrollN == 0 || cfg.constUnrollMaxTrip == 0 ||
      cfg.constUnrollMaxBody == 0 || cfg.constUnrollBudget == 0) = true
  · rw [ite_eq_left hCfg] at hc; cases hc
  · rw [ite_eq_right hCfg] at hc
    by_cases hBad : (zpLoops (stripJnzTrue body) > 0 ||
        zpSize (stripJnzTrue body) > cfg.constUnrollMaxBody ||
        zpJumps 0 (stripJnzFalse body) > 0) = true
    · rw [ite_eq_left hBad] at hc; cases hc
    · rw [ite_eq_right hBad] at hc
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
        | none => rw [hr] at ha; cases bnd <;> cases ha
        | some initVal =>
          cases bnd with
          | var _ => rw [hr] at ha; cases ha
          | imm bndVal =>
            rw [hr] at ha; dsimp only at ha
            cases ht : constTripCount? w isLt initVal bndVal with
            | none => rw [ht] at ha; cases ha
            | some trip =>
              rw [ht] at ha; dsimp only at ha
              by_cases hCond : (1 ≤ trip && trip ≤ cfg.constUnrollMaxTrip &&
                  trip * zpSize (stripJnzTrue body) ≤ cfg.constUnrollBudget) = true
              · rw [ite_eq_left hCond] at ha; injection ha with ha
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                exact ⟨initVal, bndVal, trip, rfl, rfl, ht, hCond.1.1, ha.symm⟩
              · rw [ite_eq_right hCond] at ha; cases ha
      have hc0 := singleJump0_elim hc; clear hc
      rcases hc0 with ⟨initArg, rfl, rfl, hc⟩ | ⟨initArg, rfl, rfl, hc⟩
      · cases hm : matchCountedBody true #[] body with
        | none => rw [hm] at hc; cases hc
        | some fb =>
          rw [hm] at hc
          cases fb with
          | b64 _ _ => cases hc
          | b32 isLt bnd =>
            obtain ⟨iv, bv, tr, hrv, rfl, ht, ht1, hEq⟩ := unpArm 32 isLt initArg bnd hc
            exact Or.inl ⟨initArg, iv, bv, isLt, tr, rfl, rfl, hrv, rfl, ht, ht1, hEq⟩
      · cases hm : matchCountedBody false #[] body with
        | none => rw [hm] at hc; cases hc
        | some fb =>
          rw [hm] at hc
          cases fb with
          | b32 _ _ => cases hc
          | b64 isLt bnd =>
            obtain ⟨iv, bv, tr, hrv, rfl, ht, ht1, hEq⟩ := unpArm 64 isLt initArg bnd hc
            exact Or.inr ⟨initArg, iv, bv, isLt, tr, rfl, rfl, hrv, rfl, ht, ht1, hEq⟩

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

/-! ## Section 4: `stripJnzTrue_wp`, `stripJnzFalse_wp`, `mkUnrollChain_wp`, &
`unrollCountedSingle_wp` -/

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
    by_cases hcj : (countJumpTarget 0 t == 1 && checkTrueArmCounted is32 env 0 t) = true
    · rw [ite_eq_left hcj] at hm
      rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cA =>
        rw [hdc] at hwp; dsimp only at hwp; rw [wp_jnz] at hwp
        have hRel := argToSym_correct hEnv c hdc
        cases hc : argToSym is32 env c <;> rw [hc] at hm hRel <;> dsimp only at hm <;>
          first
          | cases hm
          | (cases is32 <;> cases hm <;>
              (dsimp only [mkFBTy] at hFb; cases hFb
               rcases hRel with ⟨_, bndA', hBnd', hCEq⟩; rw [hBnd] at hBnd'; cases hBnd'
               dsimp only [stripJnzTrue]
               exact hwp.1 (by
                 dsimp only [cmpBoundOk] at hCmp; rw [sigma_val_eq hCEq]; exact hCmp)))
    · rw [ite_eq_right hcj] at hm; cases hm
  | .roAddr _ _, _, _, _, _, hm, _ | .fnAddr _ _, _, _, _, _, hm, _
  | .load _ _ _, _, _, _, _, hm, _
  | .store _ _ _, _, _, _, _, hm, _
  | .call _ _ _ _ _, _, _, _, _, hm, _
  | .callInd _ _ _ _, _, _, _, _, hm, _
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
  | .jnz c t _, env, vsLocal, _, hEnv, hm, hwp => by
    dsimp only [matchCountedBody] at hm
    by_cases hcj : (countJumpTarget 0 t == 1 && checkTrueArmCounted is32 env 0 t) = true
    · rw [ite_eq_left hcj] at hm
      rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg (vsLocal ++ ⟨IvTy is32, iVal⟩ :: vsOuter) c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cA =>
        rw [hdc] at hwp; dsimp only at hwp; rw [wp_jnz] at hwp
        have hRel := argToSym_correct hEnv c hdc
        cases hc : argToSym is32 env c <;> rw [hc] at hm hRel <;> dsimp only at hm <;>
          first
          | cases hm
          | (cases is32 <;> cases hm <;>
              (dsimp only [mkFBTy] at hFb; cases hFb
               rcases hRel with ⟨_, bndA', hBnd', hCEq⟩; rw [hBnd] at hBnd'; cases hBnd'
               dsimp only [stripJnzFalse]
               exact hwp.2 (Bool.eq_false_iff.mpr (by
                 dsimp only [cmpBoundOk] at hCmp; rw [sigma_val_eq hCEq]; exact hCmp))))
    · rw [ite_eq_right hcj] at hm; cases hm
  | .roAddr _ _, _, _, _, _, hm, _ | .fnAddr _ _, _, _, _, _, hm, _
  | .load _ _ _, _, _, _, _, hm, _
  | .store _ _ _, _, _, _, _, hm, _
  | .call _ _ _ _ _, _, _, _, _, hm, _
  | .callInd _ _ _ _, _, _, _, _, hm, _
  | .jump _ _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, hm, _
  | .exit _ _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, hm, _
  | .group _ _, _, _, _, _, hm, _ => by
    dsimp only [matchCountedBody] at hm; cases hm

private theorem mkUnrollChain_succ_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter lsAny : List ((ts : List Ty) × Cont ts)}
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
        (⟨[IvTy is32], JUnr⟩ :: lsAny)) mCur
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
        dsimp only [incLoopVal, bvToNatW] at hSLt ⊢
        rw [ite_eq_left rfl] at hSLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1Lt, Nat.mod_eq_of_lt hSLt]
      | false =>
        have h1Lt : 1 < 2 ^ 64 := by decide
        dsimp only [incLoopVal, bvToNatW] at hSLt ⊢
        rw [ite_eq_right Bool.false_ne_true] at hSLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1Lt, Nat.mod_eq_of_lt hSLt]
    have hNextSpec : ∀ m', JLoop (incLoopVal is32 iCur, ()) m' →
        wp Γ Q X (denote Val Cont
          (mkUnrollChain (stripJnzTrue body) (IvTy is32) k)
          (⟨IvTy is32, incLoopVal is32 iCur⟩ :: vsOuter)
          (⟨[IvTy is32], JUnr⟩ :: lsAny)) m' := by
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
        have hLk : lookupL (⟨[IvTy is32], JUnr⟩ :: lsAny) [IvTy is32] 0 = some JUnr := by
          dsimp only [lookupL]; rw [listGet?_cons_zero_eq]; dsimp only; exact castListTy_self _ _
        rw [hLk]; dsimp only; rw [wp_jump]
        exact hDone (incLoopVal is32 iCur) m' (by omega) (by omega) hJN
      | succ k' =>
        exact mkUnrollChain_succ_wp hm hdBnd hStepLoop hDone k' (incLoopVal is32 iCur) m'
          (by omega) (by omega) hJN
    have hRes := checkTrueArmCounted_wp hNextSpec (stripJnzTrue body) [] hArm
      symExtEnvMatch_empty hSrc
    dsimp only [mkUnrollChain, List.nil_append] at hRes ⊢; exact hRes

private theorem unrollCountedSingle_wp_core {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (is32 : Bool) {w : Nat} (hw : w = if is32 then 32 else 64) {isLt : Bool}
    {initArg bnd : Arg K (.bits w)} {initA bndA : Arg Val (.bits w)} {u : Nat}
    (_hu2 : 2 ≤ u) (hu4 : u ≤ 4) {body : TFlat rs} {m : Mem 64}
    (hFlsJ0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hArm : checkTrueArmCounted is32 #[] 0 (stripJnzTrue body) = true)
    (hdInit : denoteArg vs initArg = some initA) (hdBnd : denoteArg vs bnd = some bndA)
    (hStepTrue : ∀ (J : Cont [.bits w]) (i' : BitVec w) (m' : Mem 64),
      (if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true →
      wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzTrue body) (⟨.bits w, i'⟩ :: vs)
        (⟨[.bits w], J⟩ :: ls)) m')
    (hStepFalse : ∀ (J : Cont [.bits w]) (i' : BitVec w) (m' : Mem 64),
      ¬ ((if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) →
      wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzFalse body) (⟨.bits w, i'⟩ :: vs)
        (⟨[.bits w], J⟩ :: ls)) m')
    (hJInit :
      (lfp Γ Q X (fun Js : Tup Cont [[.bits w]] =>
        denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs (pushTup Js ls))).fst
        (initA.val, ()) m)
    (hChainWp : ∀ (JLoop JDoWhile JExit JUnr : Cont [.bits w]) (i' : BitVec w) (m' : Mem 64),
      (∀ i'' m'', JLoop (i'', ()) m'' →
        wp Γ Q X (denote Val Cont body (⟨.bits w, i''⟩ :: vs) (⟨[.bits w], JLoop⟩ :: ls)) m'') →
      i'.toNat + u ≤ bndA.val.toNat → JLoop (i', ()) m' →
      (∀ (iEnd : BitVec w) (mEnd : Mem 64),
        i'.toNat < iEnd.toNat → iEnd.toNat ≤ bndA.val.toNat →
        JLoop (iEnd, ()) mEnd → JUnr (iEnd, ()) mEnd) →
      wp Γ Q X (denote Val Cont (mkUnrollChain (stripJnzTrue body) (.bits w) u)
        (⟨.bits w, i'⟩ :: vs)
        (⟨[.bits w], JUnr⟩ :: ⟨[.bits w], JDoWhile⟩ :: ⟨[.bits w], JExit⟩ :: ls)) m') :
    wp Γ Q X (denote Val Cont (mkUnrollWrapper w isLt initArg bnd body u) vs ls) m := by
  have hwEq : w = 32 ∨ w = 64 := by cases is32 <;> simp [hw]
  have huW : u < 2 ^ w := by rcases hwEq with rfl | rfl <;> omega
  dsimp only [mkUnrollWrapper]
  refine mkDoWhileTail_wp is32 hw isLt hdBnd hFlsJ0 hArm hStepTrue hStepFalse hJInit ?_
  intro JLoop JDoWhile JExit hJInit' hStepLoop hLoopTrue hLoopFalse
  dsimp only [op2]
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
    have hcInitNat : (if isLt then initA.val.toNat < bndA.val.toNat
        else initA.val.toNat ≤ bndA.val.toNat) := by
      dsimp only [cInit] at hcTrue
      cases isLt <;> dsimp only [CmpOp.evalBits] at hcTrue
      · exact of_decide_eq_true (by unfold BitVec.ule at hcTrue; exact hcTrue)
      · exact of_decide_eq_true (by unfold BitVec.ult at hcTrue; exact hcTrue)
    have hLeInit : initA.val.toNat ≤ bndA.val.toNat := by
      cases isLt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcInitNat <;> omega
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
      let cmpOp : CmpOp := if isLt then .ult else .ule
      let wb : TFlat rs :=
        .let_ (op2 (.cmp .ule (.bits w) .bool rfl) (.var 0) (.var 1))
          (.jnz (.var 0)
            (.let_ (op1 (.copy (.bits w)) (.var 1))
              (shiftTFlat 1 6 (mkUnrollChain (stripJnzTrue body) (.bits w) u)))
            (.let_ (op2 (.cmp cmpOp (.bits w) .bool rfl) (.var 1) (tArgShift 6 bnd))
              (.jnz (.var 0)
                (.jump (ts := [.bits w]) 1 (.var 2, ()))
                (.jump (ts := [.bits w]) 2 (.var 2, ())))))
      let lsTail := ⟨[.bits w], JDoWhile⟩ :: ⟨[.bits w], JExit⟩ :: ls
      have hEqGroup :
          Expr.group (sig := [[.bits w]])
            (fun Js => denoteB Val Cont (.cons (ts := [.bits w]) wb .nil) (vs4 ++ vs)
              (pushTup Js lsTail))
            (fun Js => denote Val Cont (.jump (ts := [.bits w]) 0 (tArgShift 4 initArg, ()))
              (vs4 ++ vs) (pushTup Js lsTail)) =
          Expr.group (sig := [[.bits w]])
            (fun Js : Tup Cont [[.bits w]] => Blocks.cons
              (fun xs => denote Val Cont wb (pushTup xs (vs4 ++ vs))
                (⟨[.bits w], Js.fst⟩ :: lsTail))
              Blocks.nil)
            (fun Js => denote Val Cont (.jump (ts := [.bits w]) 0 (tArgShift 4 initArg, ()))
              (vs4 ++ vs) (⟨[.bits w], Js.fst⟩ :: lsTail)) := by
        congr 1 <;> funext Js <;> rcases Js with ⟨jw, ⟨⟩⟩ <;>
          · dsimp only [pushTup]; try rw [denoteB_cons_eq, denoteB_nil_eq]; rfl
      dsimp only [wb, cmpOp, op2] at hEqGroup ⊢; rw [hEqGroup]
      let Inv : Nat → Tup Val [.bits w] → Mem 64 → Prop := fun n xs m' =>
        xs.fst.toNat ≤ bndA.val.toNat ∧ n = bndA.val.toNat - xs.fst.toNat ∧ JLoop xs m'
      refine wp_loop
        (fun JUnr xs => denote Val Cont wb (pushTup xs (vs4 ++ vs))
          (⟨[.bits w], JUnr⟩ :: lsTail))
        (fun JUnr => denote Val Cont (.jump (ts := [.bits w]) 0 (tArgShift 4 initArg, ()))
          (vs4 ++ vs) (⟨[.bits w], JUnr⟩ :: lsTail))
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
            [⟨.bits w, i'⟩] vs6 vs (⟨[.bits w], JUnr⟩ :: lsTail)
          rw [List.length_singleton] at hSh
          have hLen6 : vs6.length = 6 := rfl
          dsimp only [vs6, List.cons_append, List.nil_append] at hSh
          rw [← hLen6, hSh]
          exact hChainWp JLoop JDoWhile JExit JUnr i' m' hStepLoop (by omega) hJL
            (fun iEnd mEnd hLt hEndLe hJEnd =>
              ih (bndA.val.toNat - iEnd.toNat) (iEnd, ()) mEnd (by omega) ⟨hEndLe, rfl, hJEnd⟩)
        · intro _
          dsimp only [vs6, List.cons_append] at hV1I
          have hBndSh6 : denoteArg (⟨Ty.bool, cU⟩ :: ⟨.bits w, i'⟩ :: (vs4 ++ vs))
              (tArgShift 6 bnd) = some bndA := by
            have h6 : (⟨Ty.bool, cU⟩ :: ⟨.bits w, i'⟩ :: vs4).length = 6 := rfl
            simpa [tArgShift, ← h6, vs4, vs3] using
              (denoteArg_shiftArgAbove (vsPre := []) (⟨Ty.bool, cU⟩ :: ⟨.bits w, i'⟩ :: vs4)
                vs bnd).trans hdBnd
          rw [denote_let_eq, denoteArgs_pair_eq, hV1I, hBndSh6, wp_let]; dsimp only [Op.wp]
          refine liftOp_cmp_args_wp hwEq (o := cmpOp)
            (a := (.var i' : Arg Val (.bits w))) (b := bndA) ?_
          rw [show (Arg.var i' : Arg Val (.bits w)).val = i' from rfl]
          let cTail := cmpOp.evalBits i' bndA.val
          rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]
          dsimp only; rw [wp_jnz, show (Arg.var cTail : Arg Val Ty.bool).val = cTail from rfl]
          have hV2I : denoteArg (⟨Ty.bool, cmpOp.evalBits i' bndA.val⟩ ::
              ⟨Ty.bool, cU⟩ :: ⟨.bits w, i'⟩ :: (vs4 ++ vs)) (.var 2 : Arg K (.bits w)) =
              some (.var i') := by
            dsimp only [vs4, vs3, List.cons_append, denoteArg, lookupV, listGet?]
            rw [PassFlatKit.castTy_self]
          constructor
          · intro hcT
            have hcNat :
                (if isLt then i'.toNat < bndA.val.toNat else i'.toNat ≤ bndA.val.toNat) := by
              dsimp only [cTail, cmpOp] at hcT
              cases isLt <;> dsimp only [CmpOp.evalBits] at hcT
              · exact of_decide_eq_true (by unfold BitVec.ule at hcT; exact hcT)
              · exact of_decide_eq_true (by unfold BitVec.ult at hcT; exact hcT)
            rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_1, hV2I]
            dsimp only; rw [wp_jump]; exact hLoopTrue i' m' hcNat hJL
          · intro hcF
            have hNotNat :
                ¬ (if isLt then i'.toNat < bndA.val.toNat else i'.toNat ≤ bndA.val.toNat) := by
              intro h
              have hcT : cTail = true := by
                dsimp only [cTail, cmpOp]
                cases isLt <;> dsimp only [CmpOp.evalBits] <;>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                · unfold BitVec.ule; exact decide_eq_true h
                · unfold BitVec.ult; exact decide_eq_true h
              rw [hcF] at hcT; cases hcT
            rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_2, hV2I]
            dsimp only; rw [wp_jump]; exact hLoopFalse i' m' hNotNat hJL
      · intro JUnr hInv
        have hInitSh4 : denoteArg (vs4 ++ vs) (tArgShift 4 initArg) = some initA := by
          simpa [tArgShift, vs4, vs3] using (denoteArg_shiftArgAbove (vsPre := []) vs4 vs
            initArg).trans hdInit
        rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hInitSh4]
        dsimp only; rw [wp_jump]
        exact hInv (bndA.val.toNat - initA.val.toNat) (initA.val, ()) m ⟨hLeInit, rfl, hJInit'⟩
    · intro _
      change wp Γ Q X (denote Val Cont _ (vs3 ++ vs) _) m
      rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hInitSh3]
      dsimp only; rw [wp_jump]; exact hLoopTrue initA.val m hcInitNat hJInit'
  · intro hcF
    have hNotInitNat :
        ¬ (if isLt then initA.val.toNat < bndA.val.toNat
           else initA.val.toNat ≤ bndA.val.toNat) := by
      intro h
      have hcT : cInit = true := by
        dsimp only [cInit]
        cases isLt <;> dsimp only [CmpOp.evalBits] <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
        · unfold BitVec.ule; exact decide_eq_true h
        · unfold BitVec.ult; exact decide_eq_true h
      rw [hcF] at hcT; cases hcT
    rw [denote_jump_eq, denoteArgs_singleton_eq, lookupL_1, hInitSh1]
    dsimp only; rw [wp_jump]; exact hLoopFalse initA.val m hNotInitNat hJInit'

private theorem unrollCountedSingle_wp_case {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) (is32 : Bool) {w : Nat} (hw : w = if is32 then 32 else 64)
    {initArg bnd : Arg K (.bits w)} {isLt : Bool} {u : Nat}
    (hu2 : 2 ≤ u) (hu4 : u ≤ 4) {body : TFlat rs} {m : Mem 64}
    (hFlsJ0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hArm : checkTrueArmCounted is32 #[] 0 (stripJnzTrue body) = true)
    (hwf2 : TFlat.wfCheck (rs := rs) GOuter (pushTypes [[.bits w]] DOuter)
      (.jump (rs := rs) (ts := [.bits w]) 0 (initArg, ())) = true)
    (hBndWf : checkArg GOuter (.bits w) bnd = true)
    (hStepTrue : ∀ (J : Cont [.bits w]) (bndA : Arg Val (.bits w)) (i' : BitVec w) (m' : Mem 64),
      denoteArg vs bnd = some bndA →
      (if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true →
      wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzTrue body) (⟨.bits w, i'⟩ :: vs)
        (⟨[.bits w], J⟩ :: ls)) m')
    (hStepFalse : ∀ (J : Cont [.bits w]) (bndA : Arg Val (.bits w)) (i' : BitVec w) (m' : Mem 64),
      denoteArg vs bnd = some bndA →
      ¬ ((if isLt then decide (i' < bndA.val) else decide (i' ≤ bndA.val)) = true) →
      wp Γ Q X (denote Val Cont body (⟨.bits w, i'⟩ :: vs) (⟨[.bits w], J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzFalse body) (⟨.bits w, i'⟩ :: vs)
        (⟨[.bits w], J⟩ :: ls)) m')
    (hChainWp : ∀ {JLoop JDoWhile JExit JUnr : Cont [.bits w]} {bndA : Arg Val (.bits w)},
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
          (⟨.bits w, i'⟩ :: vs)
          (⟨[.bits w], JUnr⟩ :: ⟨[.bits w], JDoWhile⟩ :: ⟨[.bits w], JExit⟩ :: ls)) m')
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [[.bits w]]) (.cons body .nil)
        (.jump (ts := [.bits w]) 0 (initArg, ()))) vs ls) m) :
    wp Γ Q X (denote Val Cont (mkUnrollWrapper w isLt initArg bnd body u) vs ls) m := by
  have hG := ctx_diagV_of_vs (vs := vs); have hD := ctx_monoD_of_ls (ls := ls)
  have hRelV := ctxRel_refl_vs (vs := vs); have hRelL := ctxRel_refl_ls (ls := ls)
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf2
  have hInitWf : checkArg GOuter (.bits w) initArg = true := by
    have h2 := hwf2.2; dsimp only [pushTypes, checkArgs] at h2; rw [Bool.and_true] at h2; exact h2
  obtain ⟨initA, hdInit⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hInitWf)
  obtain ⟨bndA, hdBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hBndWf)
  let bodies : Tup Cont [[.bits w]] → Blocks Val Cont rs [[.bits w]] := fun Js =>
    denoteB Val Cont (.cons (ts := [.bits w]) body .nil) vs (pushTup Js ls)
  have hWfB (Js₁ Js₂ : Tup Cont [[.bits w]]) :
      WfB (List.map (fun ⟨t, v⟩ => ⟨t, (v, v)⟩) vs)
        (Js₁.zip Js₂ ++ List.map (fun ⟨ts, l⟩ => ⟨ts, (l, l)⟩) ls) (bodies Js₁) (bodies Js₂) :=
    denoteB_wf (.cons (ts := [.bits w]) body .nil) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL)
  rw [denote_group_eq] at hwp
  rw [wp_group_iff hG hD hWfB (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := [.bits w]) 0 (initArg, ())) hRelV (ctxRel_pushTup Js₁ Js₂ hRelL))]
    at hwp
  let JLoop : Cont [.bits w] := (lfp Γ Q X bodies).fst
  have hPushJs : pushTup (lfp Γ Q X bodies) ls = ⟨[.bits w], JLoop⟩ :: ls := by
    cases hEq : lfp Γ Q X bodies with | mk jl u => cases u; dsimp only [JLoop]; rw [hEq]; rfl
  have hJInit : JLoop (initA.val, ()) m := by
    rw [hPushJs, denote_jump_eq, denoteArgs_singleton_eq, lookupL_0, hdInit] at hwp
    dsimp only [vals, Arg.val] at hwp; rw [wp_jump] at hwp; exact hwp
  refine unrollCountedSingle_wp_core is32 hw hu2 hu4 hFlsJ0 hArm hdInit hdBnd
    (fun J i' m' hc => hStepTrue J bndA i' m' hdBnd hc)
    (fun J i' m' hc => hStepFalse J bndA i' m' hdBnd hc) hJInit ?_
  intro JLoop' JDoWhile JExit JUnr i' m' hStep' hSum hJL hDone
  exact hChainWp hdBnd hStep' i' m' hSum hJL hDone

private theorem stripJnzFalse_unroll2_eq {rs : List Ty} :
    (t : TFlat rs) → ZeroPeelUnroll2.stripJnzFalse t = ZeroPeel.stripJnzFalse t
  | .let_ op k => congrArg (TFlat.let_ op) (stripJnzFalse_unroll2_eq k)
  | .roAddr _ _ | .fnAddr _ _ | .stackalloc _ _ _ _ _
  | .jnz _ _ _ | .load _ _ _ | .store _ _ _ | .call _ _ _ _ _ | .callTable _ _ _ _ _
  | .callInd _ _ _ _ | .jump _ _
  | .ret _ | .exit _ _ | .hlt | .group _ _ => rfl

public theorem unrollCountedSingle_wp {Γ : Env} {rs ts0 : List Ty} {Q : Post rs} {X : XPost}
    {GOuter : List Ty} {DOuter : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes GOuter vs) (_hCtxL : CtxTypes DOuter ls)
    {unrollN : Nat} {body k res : TFlat rs} {m : Mem 64}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollCountedSingle unrollN ts0 body k = some res)
    (hwp : wp Γ Q X (denote Val Cont (.group (@TBlocks.cons rs ts0 [] body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont res vs ls) m := by
  obtain ⟨_, _, _, hFlsJ0, _, _, hu2, hu4, hCase⟩ := unrollCountedSingle_eq_some hu
  have hEmpty : SymExtEnvWf GOuter [] #[] := ⟨rfl, fun _ h => by cases h⟩
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq, Bool.and_true, Bool.and_eq_true] at hwf
  let u :=
    if hasStore (stripJnzTrue body) && zpSize (stripJnzTrue body) ≤ 36 then min unrollN 4
    else min unrollN 2
  let k' := u - 1
  have hkEq : k' + 1 = u := by dsimp only [k', u]; omega
  rcases hCase with ⟨initArg, bnd, isLt, rfl, rfl, hm, rfl⟩ |
      ⟨initArg, bnd, isLt, rfl, rfl, hm, rfl⟩ | hu2p
  · refine unrollCountedSingle_wp_case hCtxV true rfl hu2 hu4 hFlsJ0
      (matchCountedBody_checkTrueArm body hm) hwf.2 ?_ ?_ ?_ ?_ hwp
    · exact (matchCountedBody_wf (GOuter := GOuter) (D := [[i32]] ++ DOuter)
        (is32 := true) body hEmpty hwf.1 hm).2
    · intro J bndA i' m' hdBnd hc hwp'
      exact stripJnzTrue_wp rfl hdBnd (show cmpBoundOk true isLt i' bndA.val from hc)
        body symExtEnvMatch_empty hm hwp'
    · intro J bndA i' m' hdBnd hnc hwp'
      exact stripJnzFalse_wp rfl hdBnd (show ¬ cmpBoundOk true isLt i' bndA.val from hnc)
        body symExtEnvMatch_empty hm hwp'
    · intro JLoop JDoWhile JExit JUnr bndA hdBnd hStepLoop i' m' hSum hJL hDone
      change wp Γ Q X (denote Val Cont (mkUnrollChain (stripJnzTrue body) i32 u) _ _) m'
      rw [← hkEq]
      exact mkUnrollChain_succ_wp hm hdBnd hStepLoop hDone k' i' m' (Nat.le_refl _)
        (by dsimp only [bvToNatW]; rw [hkEq]; exact hSum) hJL
  · refine unrollCountedSingle_wp_case hCtxV false rfl hu2 hu4 hFlsJ0
      (matchCountedBody_checkTrueArm body hm) hwf.2 ?_ ?_ ?_ ?_ hwp
    · exact (matchCountedBody_wf (GOuter := GOuter) (D := [[i64]] ++ DOuter)
        (is32 := false) body hEmpty hwf.1 hm).2
    · intro J bndA i' m' hdBnd hc hwp'
      exact stripJnzTrue_wp rfl hdBnd (show cmpBoundOk false isLt i' bndA.val from hc)
        body symExtEnvMatch_empty hm hwp'
    · intro J bndA i' m' hdBnd hnc hwp'
      exact stripJnzFalse_wp rfl hdBnd (show ¬ cmpBoundOk false isLt i' bndA.val from hnc)
        body symExtEnvMatch_empty hm hwp'
    · intro JLoop JDoWhile JExit JUnr bndA hdBnd hStepLoop i' m' hSum hJL hDone
      change wp Γ Q X (denote Val Cont (mkUnrollChain (stripJnzTrue body) i64 u) _ _) m'
      rw [← hkEq]
      exact mkUnrollChain_succ_wp hm hdBnd hStepLoop hDone k' i' m' (Nat.le_refl _)
        (by dsimp only [bvToNatW]; rw [hkEq]; exact hSum) hJL
  · exact ZeroPeelUnroll2.unrollCounted2Single_wp hCtxV hwf.1 hwf.2
      (by rw [stripJnzFalse_unroll2_eq]) hu2p hwp

private theorem callsOk_letBindTup {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {cont : TFlat rs} (hCont : PassFlatKit.callsOkTF allowed exits cont) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (d : Nat) →
    PassFlatKit.callsOkTF allowed exits (letBindTup args d cont)
  | [], (), _ => hCont
  | _ :: _, (_, rest), d => by
    dsimp only [letBindTup]; simp only [PassFlatKit.callsOkTF_let]
    exact callsOk_letBindTup hCont rest (d + 1)

private theorem callsOk_mkUnrollChain {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (stepBody : TFlat rs) (ivTy : Ty)
    (hStep : PassFlatKit.callsOkTF allowed exits stepBody) :
    ∀ u : Nat, PassFlatKit.callsOkTF allowed exits (mkUnrollChain stepBody ivTy u)
  | 0 => trivial
  | u + 1 =>
    callsOk_inlineJumpTarget (mkUnrollChain stepBody ivTy u) ivTy
      (callsOk_mkUnrollChain stepBody ivTy hStep u) 0 0 stepBody hStep

public theorem unrollCountedSingle_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs ts0 : List Ty} {unrollN : Nat} {body k res : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hu : unrollCountedSingle unrollN ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  obtain ⟨_, _, _, _, _, _, _, _, hCase⟩ := unrollCountedSingle_eq_some hu
  have hStep := callsOk_stripJnzTrue body hb
  have hWrap : ∀ (w : Nat) (isLt : Bool) (initArg bnd : Arg K (.bits w)) (u : Nat),
      PassFlatKit.callsOkTF allowed exits
        (mkUnrollWrapper (rs := rs) w isLt initArg bnd body u) := by
    intro w isLt _ bnd u; dsimp only [mkUnrollWrapper]
    refine callsOk_mkDoWhileTail w isLt bnd hb ?_
    simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
      PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz, PassFlatKit.callsOkTF_jump, and_true]
    exact callsOk_shiftTFlat 1 6 _ (callsOk_mkUnrollChain _ (.bits w) hStep u)
  rcases hCase with ⟨initArg, bnd, isLt, rfl, rfl, _, rfl⟩ |
      ⟨initArg, bnd, isLt, rfl, rfl, _, rfl⟩ | hu2p
  · exact hWrap _ _ _ _ _
  · exact hWrap _ _ _ _ _
  · exact ZeroPeelUnroll2.unrollCounted2Single_callsOk hb hu2p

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
    dsimp only [mkConstUnrollChain, List.nil_append] at hRes ⊢; exact hRes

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
    dsimp only at hwp; rw [wp_jump] at hwp; dsimp only [vals] at hwp; rw [hInitVal] at hwp
    exact hwp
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
    cases is32 <;> cases isLt <;> dsimp only [bvToNatW] at hTrip ⊢ <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hTrip ⊢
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
  dsimp only [vals, pushTup, Arg.val]; exact hChainWp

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

/-! ## Section 5: Symbolic Fill Matcher WF (`widenFillSingle`) & `Sym64`-`SymExt` Bridge -/

private def SymOuterOk (GOuter : List Ty) : Sym64 → Prop
  | .loopI => True
  | .outer idx0 => checkArg GOuter i64 (.var idx0) = true
  | .const _ => True
  | .add a b => SymOuterOk GOuter a ∧ SymOuterOk GOuter b
  | .shlConst a _ => SymOuterOk GOuter a
  | .cmpU _ bnd => checkArg GOuter i64 bnd = true
  | .other => True

private def SymEnvWf (GOuter GLocal : List Ty) (env : Array Sym64) : Prop :=
  env.size = GLocal.length ∧ ∀ s ∈ env.toList, SymOuterOk GOuter s

private theorem symToOuterArg64_wf {GOuter : List Ty} {s : Sym64} {a : Arg K i64}
    (hs : SymOuterOk GOuter s) (hm : symToOuterArg64 s = some a) :
    checkArg GOuter i64 a = true := by
  cases s with
  | outer _ => dsimp only [symToOuterArg64] at hm; cases hm; exact hs
  | const _ => dsimp only [symToOuterArg64] at hm; cases hm; rfl
  | _ => dsimp only [symToOuterArg64] at hm; cases hm

private theorem matchOffLoop_wf {GOuter : List Ty} {s : Sym64} {off? : Option (Arg K i64)}
    (hs : SymOuterOk GOuter s) (hm : matchOffLoop s = some off?) :
    off?.all (checkArg GOuter i64) = true := by
  cases s with
  | loopI => dsimp only [matchOffLoop] at hm; cases hm; rfl
  | add a b =>
    dsimp only [SymOuterOk] at hs; dsimp only [matchOffLoop] at hm
    cases a <;> cases b <;> dsimp only at hm <;>
      first
      | (cases hm; done)
      | (rcases Option.map_eq_some_iff.mp hm with ⟨arg, harg, rfl⟩
         rw [Option.all_some]
         first | exact symToOuterArg64_wf hs.1 harg | exact symToOuterArg64_wf hs.2 harg)
  | _ => dsimp only [matchOffLoop] at hm; cases hm

private theorem matchAddr_wf {GOuter : List Ty} {s : Sym64} {sh : Nat}
    {res : Arg K i64 × Option (Arg K i64)}
    (hs : SymOuterOk GOuter s) (hm : matchAddr sh s = some res) :
    checkArg GOuter i64 res.1 = true ∧ res.2.all (checkArg GOuter i64) = true := by
  cases s with
  | add x y =>
    dsimp only [SymOuterOk] at hs
    dsimp only [matchAddr] at hm
    let chk (p idx : Sym64) : Option (Arg K i64 × Option (Arg K i64)) :=
      match symToOuterArg64 p with
      | some base =>
        if (sh == 0) = true then Option.map (fun x => (base, x)) (matchOffLoop idx)
        else
          match idx with
          | .shlConst inner s =>
            if (s == sh) = true then Option.map (fun x => (base, x)) (matchOffLoop inner)
            else none
          | _ => none
      | none => none
    have check_wf : ∀ p idx : Sym64, SymOuterOk GOuter p → SymOuterOk GOuter idx →
        chk p idx = some res →
        checkArg GOuter i64 res.1 = true ∧ res.2.all (checkArg GOuter i64) = true := by
      intro p idx hp hidx hc; dsimp only [chk] at hc
      cases hso : symToOuterArg64 p with
      | none => rw [hso] at hc; cases hc
      | some base =>
        rw [hso] at hc; dsimp only at hc
        have hb := symToOuterArg64_wf hp hso
        by_cases hsh0 : (sh == 0) = true
        · rw [ite_eq_left hsh0] at hc
          rcases Option.map_eq_some_iff.mp hc with ⟨off?, hoff, rfl⟩
          exact ⟨hb, matchOffLoop_wf hidx hoff⟩
        · rw [ite_eq_right hsh0] at hc
          cases idx with
          | shlConst inner s =>
            dsimp only [SymOuterOk] at hidx; dsimp only at hc
            by_cases hsEq : (s == sh) = true
            · rw [ite_eq_left hsEq] at hc
              rcases Option.map_eq_some_iff.mp hc with ⟨off?, hoff, rfl⟩
              exact ⟨hb, matchOffLoop_wf hidx hoff⟩
            · rw [ite_eq_right hsEq] at hc; cases hc
          | _ => cases hc
    change (match chk x y with | some r => some r | none => chk y x) = some res at hm
    cases hxy : chk x y with
    | some r => rw [hxy] at hm; cases hm; exact check_wf x y hs.1 hs.2 hxy
    | none => rw [hxy] at hm; exact check_wf y x hs.2 hs.1 hm
  | _ => dsimp only [matchAddr] at hm; cases hm

public theorem argToSym64_var (env : Array Sym64) {t : Ty} (idx : K t) :
    argToSym64 env (.var idx) =
      if idx < env.size then env[env.size - 1 - idx]!
      else if t == i64 then
        if idx == env.size then .loopI else .outer (idx - (env.size + 1))
      else .other := by
  cases t with
  | bool | float _ | pair _ _ => rfl
  | bits w => peel_w64 w <;> rfl

private theorem argToSym64_wf {GOuter GLocal : List Ty} {env : Array Sym64}
    (hwf : SymEnvWf GOuter GLocal env) {t : Ty} {a : Arg K t}
    (ha : checkArg (GLocal ++ i64 :: GOuter) t a = true) :
    SymOuterOk GOuter (argToSym64 env a) := by
  cases a with
  | imm _ =>
    cases t with
    | bool | float _ | pair _ _ => trivial
    | bits w => peel_w64 w <;> trivial
  | var idx =>
    rw [argToSym64_var]; dsimp only [K] at idx ha
    by_cases hlt : idx < env.size
    · rw [ite_eq_left hlt]
      have hidx : env.size - 1 - idx < env.size := by omega
      rw [getElem!_pos env (env.size - 1 - idx) hidx]
      exact hwf.2 _ (Array.getElem_mem_toList hidx)
    · rw [ite_eq_right hlt]
      by_cases ht : (t == i64) = true
      · rw [ite_eq_left ht]; rw [beq_iff_eq] at ht; subst ht
        by_cases heq : (idx == env.size) = true
        · rw [ite_eq_left heq]; trivial
        · rw [ite_eq_right heq]
          have hlen := hwf.1; dsimp only [K] at *; simp only [beq_iff_eq] at heq
          have hge' : GLocal.length ≤ idx := by omega
          dsimp only [checkArg] at ha
          rw [listGet?_append_drop GLocal (i64 :: GOuter) idx hge',
            show idx - GLocal.length = (idx - (GLocal.length + 1)) + 1 by omega] at ha
          dsimp only [SymOuterOk, checkArg]
          rw [show idx - (env.size + 1) = idx - (GLocal.length + 1) by omega]; exact ha
      · rw [ite_eq_right ht]; trivial

private theorem symEnvWf_push {GOuter GLocal : List Ty} {env : Array Sym64}
    (hwf : SymEnvWf GOuter GLocal env) (ts : List Ty) (sy : List Sym64)
    (hlen : sy.length = ts.length) (hok : ∀ s ∈ sy, SymOuterOk GOuter s) :
    SymEnvWf GOuter (pushTypes ts GLocal) (env ++ sy.toArray) := by
  refine ⟨by rw [Array.size_append, hwf.1, List.size_toArray, hlen, pushTypes_length,
    Nat.add_comm], fun s hs => ?_⟩
  rw [Array.toList_append, List.toList_toArray, List.mem_append] at hs
  exact hs.elim (hwf.2 s) (hok s)

private theorem symOuterOk_cmpU {GOuter : List Ty} (isLt : Bool) {s : Sym64}
    (hs : SymOuterOk GOuter s) :
    SymOuterOk GOuter ((Option.map (Sym64.cmpU isLt) (symToOuterArg64 s)).getD .other) := by
  cases hso : symToOuterArg64 s with
  | none => exact trivial
  | some _ => exact symOuterOk_cmpU_aux hs hso
where
  symOuterOk_cmpU_aux {GOuter : List Ty} {s : Sym64} {a : Arg K i64}
      (hs : SymOuterOk GOuter s) (hso : symToOuterArg64 s = some a) :
      checkArg GOuter i64 a = true :=
    symToOuterArg64_wf hs hso

private theorem evalSymOp_wf {GOuter GLocal : List Ty} {env : Array Sym64}
    (hwf : SymEnvWf GOuter GLocal env) {ts : List Ty} (op : Op K ts)
    (hargs : checkArgs (GLocal ++ i64 :: GOuter) op.args = true) :
    SymEnvWf GOuter (pushTypes ts GLocal) (env ++ (evalSymOp env op).toArray) := by
  refine symEnvWf_push hwf ts (evalSymOp env op) (evalSymOp_len env op) ?_
  have hOth : ∀ {ts' : List Ty} {op' : Op K ts'},
      evalSymOp1 env op' = none → ∀ s ∈ evalSymOp env op', SymOuterOk GOuter s := by
    intro ts' op' h1 s hs
    dsimp only [evalSymOp] at hs; rw [h1] at hs
    have hs' : s ∈ ts'.map fun _ => Sym64.other := by
      cases ts' with | nil => exact hs | cons _ tl => cases tl <;> exact hs
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs'; exact trivial
  cases op with
  | mk code args =>
    cases code with
    | copy t =>
      by_cases ht : t = i64
      · subst ht
        dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl]
        intro s hs; cases hs with
        | head =>
          dsimp only [checkArgs] at hargs; rw [Bool.and_true] at hargs
          exact argToSym64_wf hwf hargs
        | tail _ h => cases h
      · exact hOth (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
    | add t =>
      by_cases ht : t = i64
      · subst ht; rcases args with ⟨a, b, ⟨⟩⟩
        dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl]
        intro s hs; cases hs with
        | head =>
          rw [checkArgs_pair_eq, Bool.and_eq_true] at hargs
          exact ⟨argToSym64_wf hwf hargs.1, argToSym64_wf hwf hargs.2⟩
        | tail _ h => cases h
      · exact hOth (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
    | shl t =>
      by_cases ht : t = i64
      · subst ht; rcases args with ⟨a, b, ⟨⟩⟩
        rw [checkArgs_pair_eq, Bool.and_eq_true] at hargs
        dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl]
        cases argToSym64 env b <;> intro s hs <;> cases hs with
        | head => first | exact trivial | exact argToSym64_wf hwf hargs.1
        | tail _ h => cases h
      · exact hOth (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
    | cmp o t _ _ =>
      by_cases ht : t = i64
      · subst ht; rcases args with ⟨a, b, ⟨⟩⟩
        rw [checkArgs_pair_eq, Bool.and_eq_true] at hargs
        have hsa := argToSym64_wf hwf hargs.1
        have hsb := argToSym64_wf hwf hargs.2
        dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl]
        intro s hs; cases hs with
        | head =>
          cases o <;>
            first
            | exact trivial
            | (cases argToSym64 env a <;>
                first | exact trivial | exact symOuterOk_cmpU _ hsb)
            | (cases argToSym64 env b <;>
                first | exact trivial | exact symOuterOk_cmpU _ hsa)
        | tail _ h => cases h
      · exact hOth (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
    | _ => exact hOth rfl

private theorem matchBodyTail_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {isLt : Bool} {bnd : Arg K i64} {spec : FillSpec} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym64} →
    SymEnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ i64 :: GOuter) D = true →
    matchBodyTail env isLt bnd tf = some spec →
    checkArg GOuter i64 spec.base = true ∧ spec.off?.all (checkArg GOuter i64) = true ∧
      spec.shift ≤ 3 ∧ spec.bound = bnd ∧ spec.isLt = isLt
  | .let_ op k, GLocal, env, hwf, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchBodyTail] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      have hk := htf.2
      rw [pushTypes_append] at hk
      exact matchBodyTail_wf k (evalSymOp_wf hwf op htf.1) hk hm
    · rw [ite_eq_right hp] at hm; cases hm
  | .store valArg addrArg cont, GLocal, env, hwf, htf, hm => by
    rw [wfCheck_store_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchBodyTail] at hm
    cases valArg with
    | imm v =>
      dsimp only at hm
      cases hsp : splatVal64 v with
      | none => rw [hsp] at hm; cases hm
      | some p =>
        rcases p with ⟨shift, fill64⟩
        rw [hsp] at hm; dsimp only at hm
        cases hma : matchAddr shift (argToSym64 env addrArg) with
        | none => rw [hma] at hm; cases hm
        | some bp =>
          rcases bp with ⟨base, off?⟩
          rw [hma] at hm; dsimp only at hm
          by_cases hchk : checkJump0Inc1 env cont = true
          · rw [ite_eq_left hchk] at hm; cases hm
            have hwfA := matchAddr_wf (argToSym64_wf hwf htf.1.2) hma
            have hsp' := splatVal64_spec v hsp
            exact ⟨hwfA.1, hwfA.2, hsp'.1, rfl, rfl⟩
          · rw [ite_eq_right hchk] at hm; cases hm
    | var _ => cases hm
  | .roAddr _ _, _, _, _, _, hm | .fnAddr _ _, _, _, _, _, hm
  | .load _ _ _, _, _, _, _, hm | .call _ _ _ _ _, _, _, _, _, hm | .callInd _ _ _ _, _, _, _, _, hm
  | .jnz _ _ _, _, _, _, _, hm | .jump _ _, _, _, _, _, hm
  | .ret _, _, _, _, _, hm | .exit _ _, _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group _ _, _, _, _, _, hm => by
    dsimp only [matchBodyTail] at hm; cases hm

private theorem matchFillBody_wf {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {spec : FillSpec} :
    (tf : TFlat rs) → {GLocal : List Ty} → {env : Array Sym64} →
    SymEnvWf GOuter GLocal env →
    tf.wfCheck (GLocal ++ i64 :: GOuter) D = true →
    matchFillBody env tf = some spec →
    checkArg GOuter i64 spec.bound = true ∧
      checkArg GOuter i64 spec.base = true ∧
      spec.off?.all (checkArg GOuter i64) = true ∧ spec.shift ≤ 3
  | .let_ op k, GLocal, env, hwf, htf, hm => by
    rw [wfCheck_let_eq, Bool.and_eq_true] at htf
    dsimp only [matchFillBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      have hk := htf.2
      rw [pushTypes_append] at hk
      exact matchFillBody_wf k (evalSymOp_wf hwf op htf.1) hk hm
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t e, GLocal, env, hwf, htf, hm => by
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true] at htf
    dsimp only [matchFillBody] at hm
    cases hc : argToSym64 env c with
    | cmpU isLt bnd =>
      rw [hc] at hm; dsimp only at hm
      have hcb : SymOuterOk GOuter (argToSym64 env c) := argToSym64_wf hwf htf.1.1
      rw [hc] at hcb
      have ht := matchBodyTail_wf t hwf htf.1.2 hm
      rcases ht with ⟨hb, ho, hsh, hbeq, _⟩
      exact ⟨hbeq ▸ hcb, hb, ho, hsh⟩
    | loopI | outer _ | const _ | add _ _ | shlConst _ _ | other =>
      rw [hc] at hm; cases hm
  | .roAddr _ _, _, _, _, _, hm | .fnAddr _ _, _, _, _, _, hm
  | .load _ _ _, _, _, _, _, hm | .store _ _ _, _, _, _, _, hm
  | .call _ _ _ _ _, _, _, _, _, hm | .callInd _ _ _ _, _, _, _, _, hm
  | .jump _ _, _, _, _, _, hm
  | .ret _, _, _, _, _, hm | .exit _ _, _, _, _, _, hm
  | .hlt, _, _, _, _, hm | .group _ _, _, _, _, _, hm => by
    dsimp only [matchFillBody] at hm; cases hm

public theorem matchFillBody_wf_empty {rs : List Ty} {GOuter : List Ty} {D : List (List Ty)}
    {spec : FillSpec} (tf : TFlat rs) (htf : tf.wfCheck (i64 :: GOuter) D = true)
    (hm : matchFillBody #[] tf = some spec) :
    checkArg GOuter i64 spec.bound = true ∧ checkArg GOuter i64 spec.base = true ∧
      spec.off?.all (checkArg GOuter i64) = true ∧ spec.shift ≤ 3 :=
  matchFillBody_wf tf (GLocal := []) ⟨rfl, fun _ h => by cases h⟩ htf hm

public theorem widenFillSingle_eq_some {rs : List Ty} {unrollN : Nat} {constEnv : ConstEnv}
    {ts0 : List Ty} {body k res : TFlat rs}
    (hw : widenFillSingle unrollN ts0 body k constEnv = some res) :
    1 ≤ unrollN ∧ unrollN ≤ 64 ∧ ts0 = [i64] ∧
    ∃ (initArg : Arg K i64) (spec : FillSpec),
      k = @TFlat.jump rs [i64] 0 (initArg, ()) ∧ matchFillBody #[] body = some spec ∧
      let st : StoreSpec :=
        { base := spec.base, off? := spec.off?, shift := spec.shift, fill64 := spec.fill64 }
      (trySmallConstFill unrollN constEnv 64 spec.isLt initArg spec.bound st body = some res ∨
       (zpJumps 0 (stripJnzFalse body) = 0 ∧
        res = mkWideWrapper spec unrollN initArg body)) := by
  dsimp only [widenFillSingle] at hw
  by_cases hBad : (unrollN == 0 || unrollN > 64) = true
  · rw [ite_eq_left hBad] at hw; cases hw
  · rw [ite_eq_right hBad] at hw
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hBad
    have hw0 := singleJump0_64_elim hw; clear hw
    obtain ⟨initArg, rfl, rfl, hw⟩ := hw0
    cases hm : matchFillBody #[] body with
    | none => rw [hm] at hw; cases hw
    | some spec =>
      rw [hm] at hw; dsimp only at hw
      cases hts : trySmallConstFill unrollN constEnv 64 spec.isLt initArg
          spec.bound
          { base := spec.base, off? := spec.off?, shift := spec.shift,
            fill64 := spec.fill64 } body with
      | some g =>
        rw [hts] at hw; cases hw
        exact ⟨by omega, by omega, rfl, initArg, spec, rfl, rfl, Or.inl hts⟩
      | none =>
        rw [hts] at hw; dsimp only at hw
        by_cases hzp : (zpJumps 0 (stripJnzFalse body) == 0) = true
        · rw [ite_eq_left hzp] at hw; cases hw
          exact ⟨by omega, by omega, rfl, initArg, spec, rfl, rfl,
            Or.inr ⟨beq_iff_eq.mp hzp, rfl⟩⟩
        · rw [ite_eq_right hzp] at hw; cases hw

public theorem wfCheck_widenFillSingle {rs : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {unrollN : Nat} {constEnv : ConstEnv} {ts0 : List Ty} {body k res : TFlat rs}
    (hwfG : (TFlat.group (sig := [ts0]) (.cons body .nil) k).wfCheck GOuter DOuter = true)
    (hw : widenFillSingle unrollN ts0 body k constEnv = some res) :
    res.wfCheck GOuter DOuter = true := by
  obtain ⟨hunroll1, _, rfl, initArg, spec, rfl, hm, hSub⟩ := widenFillSingle_eq_some hw
  have hunroll : 0 < unrollN := Nat.lt_of_lt_of_le (by omega) hunroll1
  rw [wfCheck_group_eq, wfCheckB_cons_eq, wfCheckB_nil_eq,
    Bool.and_true, Bool.and_eq_true] at hwfG
  rcases hwfG with ⟨hBodyWf, hJumpWf⟩
  have hInit : checkArg GOuter i64 initArg = true := by
    rw [wfCheck_jump_eq, Bool.and_eq_true] at hJumpWf
    have hj := hJumpWf.2
    dsimp only [pushTypes, checkArgs] at hj
    rw [Bool.and_true] at hj; exact hj
  have hSpec := matchFillBody_wf_empty body hBodyWf hm
  rcases hSub with hts | ⟨_, rfl⟩
  · exact wfCheck_trySmallConstFill hBodyWf hSpec.2.1 hSpec.2.2.1 hts
  · exact wfCheck_mkWideWrapper hunroll hInit hSpec.1 hSpec.2.1 hSpec.2.2.1 hBodyWf

private def Sym64ExtOk : Sym64 → SymExt → Prop
  | .loopI, se => se = .loopI
  | .outer idx0, se => se = .outer64 idx0
  | .const v, se => se = .const64 v
  | .add a b, se => ∃ a' b', se = .add64 a' b' ∧ Sym64ExtOk a a' ∧ Sym64ExtOk b b'
  | .shlConst a s, se => ∃ a', se = .shlConst64 a' s ∧ Sym64ExtOk a a'
  | .cmpU isLt bnd, se => se = .cmpU64 isLt bnd
  | .other, _ => True

private def Sym64ExtEnvOk (env : Array Sym64) (env' : Array SymExt) : Prop :=
  env.size = env'.size ∧
  ∀ k, k < env.size → Sym64ExtOk env[env.size - 1 - k]! env'[env'.size - 1 - k]!

private theorem sym64ExtEnvOk_push1 {env : Array Sym64} {env' : Array SymExt}
    (hE : Sym64ExtEnvOk env env') {s : Sym64} {se : SymExt} (hs : Sym64ExtOk s se) :
    Sym64ExtEnvOk (env ++ #[s]) (env' ++ #[se]) := by
  have hLen := hE.1
  refine ⟨by simp [hLen], fun k hk => ?_⟩
  rw [Array.size_append, show #[s].size = 1 by rfl] at hk
  cases k with
  | zero =>
    simp only [Array.size_append, List.size_toArray, List.length_singleton, Nat.sub_zero,
      Nat.add_sub_cancel, array_getElem!_push_last]
    exact hs
  | succ k' =>
    have hk' : k' < env.size := by omega
    rw [Array.size_append, Array.size_append, show #[s].size = 1 by rfl,
      show #[se].size = 1 by rfl, show env.size + 1 - 1 - (k' + 1) = env.size - 1 - k' by omega,
      show env'.size + 1 - 1 - (k' + 1) = env'.size - 1 - k' by omega,
      array_getElem!_append_left env #[s] _ (by omega),
      array_getElem!_append_left env' #[se] _ (by omega)]
    exact hE.2 k' hk'

private theorem sym64ExtEnvOk_push_other {env : Array Sym64} {env' : Array SymExt}
    (hE : Sym64ExtEnvOk env env') : {ts : List Ty} → (sy : List SymExt) →
    sy.length = ts.length →
    Sym64ExtEnvOk (env ++ (ts.map fun _ => Sym64.other).toArray) (env' ++ sy.toArray)
  | [], [], _ => by
    have ha : (([] : List Sym64)).toArray = #[] := rfl
    have hb : (([] : List SymExt)).toArray = #[] := rfl
    rw [List.map_nil, ha, hb, Array.append_empty, Array.append_empty]; exact hE
  | t :: tsTail, se :: sy, hlen => by
    have hA : env ++ ((t :: tsTail).map fun _ => Sym64.other).toArray =
        (env ++ #[Sym64.other]) ++ (tsTail.map fun _ => Sym64.other).toArray := by
      apply Array.toList_inj.mp; simp [List.map_cons]
    have hB : env' ++ (se :: sy).toArray = (env' ++ #[se]) ++ sy.toArray := by
      apply Array.toList_inj.mp; simp
    rw [hA, hB]
    exact sym64ExtEnvOk_push_other (sym64ExtEnvOk_push1 hE (s := .other) (se := se) trivial) sy
      (Nat.succ.inj hlen)

private theorem argToSym_var_eq (is32 : Bool) (env : Array SymExt) {t : Ty} (idx : K t) :
    argToSym is32 env (.var idx) =
      if idx < env.size then env[env.size - 1 - idx]!
      else if idx == env.size then (if (is32 && t == i32) || (!is32 && t == i64) then .loopI
        else .other)
      else if t == i64 then .outer64 (idx - (env.size + 1))
      else if t == i32 then .outer32 (idx - (env.size + 1))
      else .other := by
  cases t with
  | bool | float _ | pair _ _ => rfl
  | bits w => peel_w64 w <;> rfl

private theorem argToSym64_extOk {env : Array Sym64} {env' : Array SymExt}
    (hE : Sym64ExtEnvOk env env') {t : Ty} (a : Arg K t) :
    Sym64ExtOk (argToSym64 env a) (argToSym false env' a) := by
  cases a with
  | imm c =>
    cases t with
    | bool | float _ | pair _ _ => trivial
    | bits w => peel_w64 w <;> first | rfl | trivial
  | var idx =>
    rw [argToSym64_var, argToSym_var_eq]
    by_cases hLt : idx < env.size
    · rw [ite_eq_left hLt, ite_eq_left (hE.1 ▸ hLt)]; exact hE.2 idx hLt
    · rw [ite_eq_right hLt, ite_eq_right (fun hx => hLt (hE.1 ▸ hx))]
      by_cases ht : t = i64
      · subst ht; rw [ite_eq_left (beq_self_eq_true i64)]
        by_cases hEq : idx = env.size
        · subst hEq
          rw [ite_eq_left (beq_self_eq_true env.size),
            ite_eq_left (by simp only [hE.1, beq_self_eq_true])]
          rfl
        · have hEq' : (idx == env'.size) = false := by
            apply beq_false_of_ne; intro hx; exact hEq (hE.1 ▸ hx)
          rw [ite_eq_right (beq_false_of_ne hEq ▸ Bool.false_ne_true),
            ite_eq_right (by rw [hEq']; exact Bool.false_ne_true),
            ite_eq_left (beq_self_eq_true i64), hE.1]
          rfl
      · rw [ite_eq_right (beq_false_of_ne ht ▸ Bool.false_ne_true)]; exact trivial

private theorem matchInc1_extOk {s : Sym64} {se : SymExt} (h : Sym64ExtOk s se)
    (hm : matchInc1 s = true) : matchInc1Ext false se = true := by
  cases s with
  | add a b =>
    rcases h with ⟨a', b', rfl, ha, hb⟩
    cases a with
    | loopI =>
      rw [ha]
      cases b with
      | const v =>
        rw [hb]
        rcases v with ⟨⟨_ | _ | _, _⟩⟩ <;> try cases hm
        rfl
      | _ => cases hm
    | const v =>
      rw [ha]
      rcases v with ⟨⟨_ | _ | _, _⟩⟩ <;> try cases hm
      cases b with
      | loopI => rw [hb]; rfl
      | _ => cases hm
    | _ => cases hm
  | _ => cases hm

private theorem symToOuterArg64_extOk {s : Sym64} {se : SymExt} (h : Sym64ExtOk s se)
    {a : Arg K i64} (hm : symToOuterArg64 s = some a) :
    symToOuterArg64Ext se = some a := by
  cases s with
  | outer idx0 => dsimp only [symToOuterArg64] at hm; cases hm; rw [h]; rfl
  | const v => dsimp only [symToOuterArg64] at hm; cases hm; rw [h]; rfl
  | _ => cases hm

private theorem evalSymCmp_extOk {env : Array Sym64} {env' : Array SymExt}
    (hE : Sym64ExtEnvOk env env') (o : CmpOp) (a b : Arg K i64) :
    Sym64ExtOk
      ((match o, argToSym64 env a, argToSym64 env b with
        | .ult, .loopI, _ => Option.map (Sym64.cmpU true) (symToOuterArg64 (argToSym64 env b))
        | .ule, .loopI, _ => Option.map (Sym64.cmpU false) (symToOuterArg64 (argToSym64 env b))
        | .ugt, _, .loopI => Option.map (Sym64.cmpU true) (symToOuterArg64 (argToSym64 env a))
        | .uge, _, .loopI => Option.map (Sym64.cmpU false) (symToOuterArg64 (argToSym64 env a))
        | _, _, _ => none).getD .other)
      ((match o, argToSym false env' a, argToSym false env' b with
        | .ult, .loopI, _ => (symToOuterArg64Ext (argToSym false env' b)).map (SymExt.cmpU64 true)
        | .ule, .loopI, _ => (symToOuterArg64Ext (argToSym false env' b)).map (SymExt.cmpU64 false)
        | .ugt, _, .loopI => (symToOuterArg64Ext (argToSym false env' a)).map (SymExt.cmpU64 true)
        | .uge, _, .loopI => (symToOuterArg64Ext (argToSym false env' a)).map (SymExt.cmpU64 false)
        | _, _, _ => none).getD .other) := by
  have ha' := argToSym64_extOk hE a
  have hb' := argToSym64_extOk hE b
  cases o with
  | ult =>
    cases hsa : argToSym64 env a with
    | loopI =>
      rw [hsa] at ha'; dsimp only [Sym64ExtOk] at ha'; rw [ha']
      cases hsb : argToSym64 env b with
      | outer _ => rw [hsb] at hb'; dsimp only [Sym64ExtOk] at hb'; rw [hb']; rfl
      | const _ => rw [hsb] at hb'; dsimp only [Sym64ExtOk] at hb'; rw [hb']; rfl
      | loopI | add _ _ | shlConst _ _ | cmpU _ _ | other => exact trivial
    | _ => exact trivial
  | ule =>
    cases hsa : argToSym64 env a with
    | loopI =>
      rw [hsa] at ha'; dsimp only [Sym64ExtOk] at ha'; rw [ha']
      cases hsb : argToSym64 env b with
      | outer _ => rw [hsb] at hb'; dsimp only [Sym64ExtOk] at hb'; rw [hb']; rfl
      | const _ => rw [hsb] at hb'; dsimp only [Sym64ExtOk] at hb'; rw [hb']; rfl
      | loopI | add _ _ | shlConst _ _ | cmpU _ _ | other => exact trivial
    | _ => exact trivial
  | ugt =>
    cases hsb : argToSym64 env b with
    | loopI =>
      rw [hsb] at hb'; dsimp only [Sym64ExtOk] at hb'; rw [hb']
      cases hsa : argToSym64 env a with
      | outer _ => rw [hsa] at ha'; dsimp only [Sym64ExtOk] at ha'; rw [ha']; rfl
      | const _ => rw [hsa] at ha'; dsimp only [Sym64ExtOk] at ha'; rw [ha']; rfl
      | loopI | add _ _ | shlConst _ _ | cmpU _ _ | other => exact trivial
    | _ => exact trivial
  | uge =>
    cases hsb : argToSym64 env b with
    | loopI =>
      rw [hsb] at hb'; dsimp only [Sym64ExtOk] at hb'; rw [hb']
      cases hsa : argToSym64 env a with
      | outer _ => rw [hsa] at ha'; dsimp only [Sym64ExtOk] at ha'; rw [ha']; rfl
      | const _ => rw [hsa] at ha'; dsimp only [Sym64ExtOk] at ha'; rw [ha']; rfl
      | loopI | add _ _ | shlConst _ _ | cmpU _ _ | other => exact trivial
    | _ => exact trivial
  | eq | ne | slt | sle | sgt | sge => exact trivial

private theorem evalSymOp_extOk {env : Array Sym64} {env' : Array SymExt}
    (hE : Sym64ExtEnvOk env env') {ts : List Ty} (op : Op K ts) :
    Sym64ExtEnvOk (env ++ (evalSymOp env op).toArray)
      (env' ++ (evalSymOpExt false env' op).toArray) := by
  have hOth : ∀ {ts' : List Ty} (op' : Op K ts'),
      evalSymOp1 env op' = none →
      Sym64ExtEnvOk (env ++ (evalSymOp env op').toArray)
        (env' ++ (evalSymOpExt false env' op').toArray) := by
    intro ts' op' h1
    have hEq : evalSymOp env op' = ts'.map (fun _ => Sym64.other) := by
      dsimp only [evalSymOp]; rw [h1]; cases ts' with | nil => rfl | cons _ tl => cases tl <;> rfl
    rw [hEq]; exact sym64ExtEnvOk_push_other hE _ (evalSymOpExt_len false env' op')
  rcases op with ⟨code, args⟩
  cases code with
  | copy t =>
    by_cases ht : t = i64
    · subst ht; rcases args with ⟨a, ⟨⟩⟩
      dsimp only [evalSymOp, evalSymOp1, evalSymOpExt, evalSymOp1Ext]
      rw [dite_eq_left rfl, dite_eq_left rfl]
      exact sym64ExtEnvOk_push1 hE (argToSym64_extOk hE a)
    · exact hOth _ (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
  | add t =>
    by_cases ht : t = i64
    · subst ht; rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [evalSymOp, evalSymOp1, evalSymOpExt, evalSymOp1Ext]
      rw [dite_eq_left rfl, dite_eq_left rfl]
      exact sym64ExtEnvOk_push1 hE ⟨_, _, rfl, argToSym64_extOk hE a, argToSym64_extOk hE b⟩
    · exact hOth _ (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
  | shl t =>
    by_cases ht : t = i64
    · subst ht; rcases args with ⟨a, b, ⟨⟩⟩
      cases hsb : argToSym64 env b with
      | const v =>
        have hsb' := argToSym64_extOk hE b; rw [hsb] at hsb'
        dsimp only [Sym64ExtOk] at hsb'
        dsimp only [evalSymOp, evalSymOp1, evalSymOpExt, evalSymOp1Ext]
        rw [dite_eq_left rfl, dite_eq_left rfl, hsb, hsb']
        exact sym64ExtEnvOk_push1 hE ⟨_, rfl, argToSym64_extOk hE a⟩
      | loopI | outer _ | add _ _ | shlConst _ _ | cmpU _ _ | other =>
        have hEq : evalSymOp env ⟨.shl i64, (a, b, ())⟩ = [Sym64.other] := by
          dsimp only [evalSymOp, evalSymOp1]; rw [dite_eq_left rfl, hsb]
        rw [hEq]
        exact sym64ExtEnvOk_push_other hE (ts := [i64]) _ (evalSymOpExt_len false env' _)
    · exact hOth _ (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
  | cmp o t _ h =>
    subst h
    by_cases ht : t = i64
    · subst ht; rcases args with ⟨a, b, ⟨⟩⟩
      dsimp only [evalSymOp, evalSymOp1, evalSymOpExt, evalSymOp1Ext]
      rw [dite_eq_left rfl, dite_eq_left rfl, ite_eq_right Bool.false_ne_true]
      change Sym64ExtEnvOk (env ++ #[_]) (env' ++ #[_])
      exact sym64ExtEnvOk_push1 hE (evalSymCmp_extOk hE o a b)
    · exact hOth _ (by dsimp only [evalSymOp1]; rw [dite_eq_right ht])
  | _ => exact hOth _ rfl

private theorem checkJump0Inc1_checkTrueArm {rs : List Ty} :
    (tf : TFlat rs) → {env : Array Sym64} → {env' : Array SymExt} →
    Sym64ExtEnvOk env env' →
    checkJump0Inc1 env tf = true →
    checkTrueArmCounted false env' 0 tf = true
  | .let_ op k, _, _, hE, hc => by
    dsimp only [checkJump0Inc1] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [checkTrueArmCounted]; rw [Bool.and_eq_true]
    exact ⟨hc.1, checkJump0Inc1_checkTrueArm k (evalSymOp_extOk hE op) hc.2⟩
  | .jump (ts := tsJ) j args, env, env', hE, hc => by
    rcases tsJ with _ | ⟨t0, tsRest⟩
    · cases hc
    · cases t0 with
      | bool | float _ | pair _ _ => cases hc
      | bits w =>
        peel_w64 w <;> try cases hc
        cases tsRest with
        | cons _ _ => cases hc
        | nil =>
          cases j with
          | succ _ => cases hc
          | zero =>
            rcases args with ⟨nextArg, ⟨⟩⟩
            change matchInc1 (argToSym64 env nextArg) = true at hc
            dsimp only [checkTrueArmCounted]; simp only [beq_self_eq_true, Bool.true_and]
            exact matchInc1_extOk (argToSym64_extOk hE nextArg) hc
  | .roAddr _ _, _, _, _, hc | .fnAddr _ _, _, _, _, hc
  | .load _ _ _, _, _, _, hc | .store _ _ _, _, _, _, hc | .call _ _ _ _ _, _, _, _, hc
  | .callInd _ _ _ _, _, _, _, hc
  | .jnz _ _ _, _, _, _, hc | .ret _, _, _, _, hc | .exit _ _, _, _, _, hc
  | .hlt, _, _, _, hc | .group _ _, _, _, _, hc => by cases hc

private theorem matchBodyTail_checkTrueArm {rs : List Ty} {isLt : Bool} {bnd : Arg K i64}
    {spec : FillSpec} :
    (tf : TFlat rs) → {env : Array Sym64} → {env' : Array SymExt} →
    Sym64ExtEnvOk env env' →
    matchBodyTail env isLt bnd tf = some spec →
    checkTrueArmCounted false env' 0 tf = true
  | .let_ op k, _, _, hE, hm => by
    dsimp only [matchBodyTail] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [checkTrueArmCounted]; rw [Bool.and_eq_true]
      exact ⟨hp, matchBodyTail_checkTrueArm k (evalSymOp_extOk hE op) hm⟩
    · rw [ite_eq_right hp] at hm; cases hm
  | .store valArg addrArg cont, env, _, hE, hm => by
    dsimp only [matchBodyTail] at hm
    cases valArg with
    | var _ => cases hm
    | imm v =>
      dsimp only at hm
      cases hSp : splatVal64 v with
      | none => rw [hSp] at hm; cases hm
      | some p =>
        rw [hSp] at hm; dsimp only at hm
        cases hMa : matchAddr p.1 (argToSym64 env addrArg) with
        | none => rw [hMa] at hm; cases hm
        | some bo =>
          rw [hMa] at hm; dsimp only at hm
          by_cases hChk : checkJump0Inc1 env cont = true
          · exact checkJump0Inc1_checkTrueArm cont hE hChk
          · rw [ite_eq_right hChk] at hm; cases hm
  | .roAddr _ _, _, _, _, hm | .fnAddr _ _, _, _, _, hm
  | .load _ _ _, _, _, _, hm | .call _ _ _ _ _, _, _, _, hm | .callInd _ _ _ _, _, _, _, hm
  | .jnz _ _ _, _, _, _, hm
  | .jump _ _, _, _, _, hm | .ret _, _, _, _, hm | .exit _ _, _, _, _, hm
  | .hlt, _, _, _, hm | .group _ _, _, _, _, hm => by cases hm

private theorem matchFillBody_checkTrueArm {rs : List Ty} {spec : FillSpec} :
    (tf : TFlat rs) → {env : Array Sym64} → {env' : Array SymExt} →
    Sym64ExtEnvOk env env' →
    matchFillBody env tf = some spec →
    checkTrueArmCounted false env' 0 (stripJnzTrue tf) = true
  | .let_ op k, _, _, hE, hm => by
    dsimp only [matchFillBody] at hm
    by_cases hp : isTotalPureOp op.code = true
    · rw [ite_eq_left hp] at hm
      dsimp only [stripJnzTrue, checkTrueArmCounted]; rw [Bool.and_eq_true]
      exact ⟨hp, matchFillBody_checkTrueArm k (evalSymOp_extOk hE op) hm⟩
    · rw [ite_eq_right hp] at hm; cases hm
  | .jnz c t _, env, _, hE, hm => by
    dsimp only [matchFillBody] at hm
    cases hc : argToSym64 env c with
    | cmpU isLt bnd =>
      rw [hc] at hm; dsimp only at hm
      exact matchBodyTail_checkTrueArm t hE hm
    | loopI | outer _ | const _ | add _ _ | shlConst _ _ | other => rw [hc] at hm; cases hm
  | .roAddr _ _, _, _, _, hm | .fnAddr _ _, _, _, _, hm
  | .load _ _ _, _, _, _, hm | .store _ _ _, _, _, _, hm | .call _ _ _ _ _, _, _, _, hm
  | .callInd _ _ _ _, _, _, _, hm | .jump _ _, _, _, _, hm
  | .ret _, _, _, _, hm | .exit _ _, _, _, _, hm
  | .hlt, _, _, _, hm | .group _ _, _, _, _, hm => by cases hm

public theorem matchFillBody_checkTrueArm_empty {rs : List Ty} {spec : FillSpec}
    (tf : TFlat rs) (hm : matchFillBody #[] tf = some spec) :
    checkTrueArmCounted false #[] 0 (stripJnzTrue tf) = true :=
  matchFillBody_checkTrueArm tf ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ hm

end ZeroPeel

end LeanQbe.T
