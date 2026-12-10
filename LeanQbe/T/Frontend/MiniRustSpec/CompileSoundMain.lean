/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSound

/-!
# Environment, Operator & Control-Flow WP Lemmas (`MiniRustSpec.CompileSoundMain`)

Core helper lemmas for `MiniRustSpec.CompileSoundThm` (`<= std3`, `0` sorry, `0` axiom):
- **`SEnv` lemmas**: `senv_get_set_eq`, `senv_get_set_ne`, `regEnvRel_ofTup_toTup`,
  `findLocalIdx_getElem_localSTys`.
- **Operator WP**: `emitIntBinOp_wp` for `Add`/`Sub`/`Mul`/unsigned `Div`/`Rem`.
- **Control-flow WP**: `closed_lookupRepLabel`, `findBbIdx_getElem`, `compileSwitchCases_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr
open LeanQbe.T (Arg Tup Sym CmpOp OpCode Expr Env Cont Post XPost Closed vals)

public section

/-! ## 1. `SEnv` & `SpecMap` Lookup / Update Lemmas -/

theorem senv_get_set_eq :
    ∀ {locals : List STy} (env : SEnv QVal locals) (i : Nat) {s : STy} (sv : SVal QVal s),
      locals[i]? = some s →
      (env.set i sv).get i = some ⟨s, sv⟩
  | [], (), _, _, _, h => by simp at h
  | s' :: _, (_, _), 0, s, sv, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [SEnv.set, SEnv.get]
  | _ :: _, (_, env), i + 1, _, sv, h => by
      simp only [List.getElem?_cons_succ] at h
      exact senv_get_set_eq env i sv h

theorem senv_get_set_ne :
    ∀ {locals : List STy} (env : SEnv QVal locals) {i j : Nat} {s : STy} (sv : SVal QVal s),
      i ≠ j →
      (env.set i sv).get j = env.get j
  | [], (), _, _, _, _, _ => rfl
  | s' :: _, (v, env), 0, 0, _, _, hne => absurd rfl hne
  | s' :: _, (v, env), 0, j + 1, s, sv, _ => by
      dsimp only [SEnv.set]
      by_cases h : s = s'
      · subst h; simp only [↓reduceDIte, SEnv.get]
      · simp only [h, ↓reduceDIte, SEnv.get]
  | _ :: _, (_, _), _ + 1, 0, _, _, _ => rfl
  | _ :: _, (_, env), i + 1, j + 1, _, sv, hne =>
      senv_get_set_ne env sv (fun h => hne (congrArg Nat.succ h))

theorem sval_eval_ofTup :
    ∀ {s : STy} (sv : SVal QVal s),
      (SVal.ofTup (vals sv.toTup)).eval = sv.eval
  | .unit, .unit => rfl
  | .bool, .bool _ => rfl
  | .int _ _, .int _ _ => rfl
  | .ptr, .ptr _ => rfl

theorem senv_get_ofTup_toTup :
    ∀ {locals : List STy} (env : SEnv QVal locals) (i : Nat),
      match env.get i, (SEnv.ofTup locals (vals env.toTup)).get i with
      | some ⟨s₁, v₁⟩, some ⟨s₂, v₂⟩ => ∃ h : s₁ = s₂, (h ▸ v₁).eval = v₂.eval
      | none, none => True
      | _, _ => False
  | [], (), _ => trivial
  | s :: rest, (sv, env), 0 => by
      dsimp only [SEnv.toTup, SEnv.ofTup, SEnv.get]
      rw [tupAppend_vals, tupSplit_tupAppend]
      exact ⟨rfl, (sval_eval_ofTup sv).symm⟩
  | s :: rest, (sv, env), i + 1 => by
      dsimp only [SEnv.toTup, SEnv.ofTup, SEnv.get]
      rw [tupAppend_vals, tupSplit_tupAppend]
      exact senv_get_ofTup_toTup env i

theorem regEnvRel_ofTup_toTup {pf : ParsedFn}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {qEnv : SEnv QVal pf.localSTys}
    (h : RegEnvRel pf locals qEnv) :
    RegEnvRel pf locals (SEnv.ofTup pf.localSTys (vals qEnv.toTup)) := by
  intro nm idx s hidx v hv
  obtain ⟨sv, hget, hval⟩ := h nm idx s hidx v hv
  have hgo := senv_get_ofTup_toTup qEnv idx
  rw [hget] at hgo
  cases hg2 : (SEnv.ofTup pf.localSTys (vals qEnv.toTup)).get idx with
  | none => rw [hg2] at hgo; exact hgo.elim
  | some p =>
      rw [hg2] at hgo
      rcases p with ⟨s₂, sv₂⟩
      rcases hgo with ⟨rfl, heval⟩
      exact ⟨sv₂, rfl, heval ▸ hval⟩

theorem findLocalIdx_getElem_localSTys {locs : List (LocalName × STy)} {nm : LocalName}
    {idx : Nat} {s : STy} (h : findLocalIdx locs nm = some (idx, s)) :
    (locs.map Prod.snd)[idx]? = some s := by
  unfold findLocalIdx at h
  have go : ∀ (k : Nat) (xs : List (LocalName × STy)),
      findLocalIdx.go nm k xs = some (idx, s) →
      k ≤ idx ∧ (xs.map Prod.snd)[idx - k]? = some s := by
    intro k xs
    induction xs generalizing k with
    | nil => intro hgo; simp [findLocalIdx.go] at hgo
    | cons hd tl ih =>
        intro hgo
        rcases hd with ⟨k', s'⟩
        dsimp only [findLocalIdx.go] at hgo
        by_cases heq : (k' == nm) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hgo
          rcases hgo with ⟨rfl, rfl⟩
          simp
        · simp only [heq] at hgo
          obtain ⟨hle, hget⟩ := ih (k + 1) hgo
          refine ⟨by omega, ?_⟩
          have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
          rw [hsub, List.map_cons, List.getElem?_cons_succ]
          exact hget
  simpa using (go 0 locs h).2

/-! ## 2. Operator Refinement (`emitIntBinOp_wp`) -/

/-- Unsigned-only guard for `Div`/`DivExact`/`Rem` (until signed `sdivDefined` bridge is added). -/
@[expose] def CoreBinOpOk (op : IntBinOp) (it : IntType) : Prop :=
  match op with
  | .Add | .AddUnchecked | .Sub | .SubUnchecked | .Mul | .MulUnchecked => True
  | .Div | .DivExact | .Rem => it.signed = .Unsigned
  | _ => False

private theorem arg_var_val {t : QTy} (x : QVal t) : (Arg.var x : Arg QVal t).val = x := rfl

theorem emitIntBinOp_wp {Γ : Env} {rs : List QTy} {Q : Post rs} {X : XPost} {km : Mem 64}
    (op : IntBinOp) {it : IntType}
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    (hok : CoreBinOpOk op it)
    {l r res : Int} (hl : it.canRepresent l = true) (hr : it.canRepresent r = true)
    (heval : evalIntBinOp op it l r = some res)
    {la ra : Arg QVal (.bits (it.size.raw * 8))}
    (hla : la.val = intToBitVec it l) (hra : ra.val = intToBitVec it r)
    {k : SVal QVal (.int it hsz) → Expr QVal Cont rs}
    (hk : ∀ sv, ValRel (.int it hsz) (.Int res) sv.eval → LeanQbe.T.wp Γ Q X (k sv) km) :
    LeanQbe.T.wp Γ Q X (emitIntBinOp op hsz la ra k) km := by
  cases op with
  | Add =>
      dsimp only [evalIntBinOp] at heval; cases heval
      dsimp only [emitIntBinOp]
      apply letOp2_wp
      dsimp only [OpCode.wp, LeanQbe.T.lift2, LeanQbe.T.Ty.hasFloat]
      refine hk _ ⟨canRepresent_bringInBounds it (l + r) hsz, ?_⟩
      rw [arg_var_val]
      rw [hla, hra, intToBitVec_bringInBounds it _ hsz, intToBitVec_add]
  | AddUnchecked =>
      dsimp only [evalIntBinOp] at heval
      split at heval
      · rename_i hrep; cases heval
        dsimp only [emitIntBinOp]
        apply letOp2_wp
        dsimp only [OpCode.wp, LeanQbe.T.lift2, LeanQbe.T.Ty.hasFloat]
        refine hk _ ⟨hrep, ?_⟩
        rw [arg_var_val]
        rw [hla, hra, intToBitVec_add]
      · cases heval
  | Sub =>
      dsimp only [evalIntBinOp] at heval; cases heval
      dsimp only [emitIntBinOp]
      apply letOp2_wp
      dsimp only [OpCode.wp, LeanQbe.T.lift2, LeanQbe.T.Ty.hasFloat]
      refine hk _ ⟨canRepresent_bringInBounds it (l - r) hsz, ?_⟩
      rw [arg_var_val]
      rw [hla, hra, intToBitVec_bringInBounds it _ hsz, intToBitVec_sub]
  | SubUnchecked =>
      dsimp only [evalIntBinOp] at heval
      split at heval
      · rename_i hrep; cases heval
        dsimp only [emitIntBinOp]
        apply letOp2_wp
        dsimp only [OpCode.wp, LeanQbe.T.lift2, LeanQbe.T.Ty.hasFloat]
        refine hk _ ⟨hrep, ?_⟩
        rw [arg_var_val]
        rw [hla, hra, intToBitVec_sub]
      · cases heval
  | Mul =>
      dsimp only [evalIntBinOp] at heval; cases heval
      dsimp only [emitIntBinOp]
      apply letOp2_wp
      dsimp only [OpCode.wp, LeanQbe.T.lift2, LeanQbe.T.Ty.hasFloat]
      refine hk _ ⟨canRepresent_bringInBounds it (l * r) hsz, ?_⟩
      rw [arg_var_val]
      rw [hla, hra, intToBitVec_bringInBounds it _ hsz, intToBitVec_mul]
  | MulUnchecked =>
      dsimp only [evalIntBinOp] at heval
      split at heval
      · rename_i hrep; cases heval
        dsimp only [emitIntBinOp]
        apply letOp2_wp
        dsimp only [OpCode.wp, LeanQbe.T.lift2, LeanQbe.T.Ty.hasFloat]
        refine hk _ ⟨hrep, ?_⟩
        rw [arg_var_val]
        rw [hla, hra, intToBitVec_mul]
      · cases heval
  | Div =>
      dsimp only [CoreBinOpOk] at hok
      dsimp only [evalIntBinOp] at heval
      split at heval
      · cases heval
      · rename_i hr0
        have hr0' : r ≠ 0 := by simpa [beq_iff_eq] using hr0
        split at heval
        · rename_i hrep; cases heval
          dsimp only [emitIntBinOp]; rw [hok]
          apply letOp2_wp
          dsimp only [OpCode.wp]
          obtain ⟨hne, hdiv⟩ := intToBitVec_udiv it hok hl hr hr0'
          refine ⟨hra ▸ hne, hk _ ⟨hrep, ?_⟩⟩
          rw [arg_var_val]
          rw [hla, hra, hdiv]
        · cases heval
  | DivExact =>
      dsimp only [CoreBinOpOk] at hok
      dsimp only [evalIntBinOp] at heval
      split at heval
      · cases heval
      · rename_i hcond
        have hr0' : r ≠ 0 := by
          intro h; apply hcond; simp [h]
        split at heval
        · rename_i hrep; cases heval
          dsimp only [emitIntBinOp]; rw [hok]
          apply letOp2_wp
          dsimp only [OpCode.wp]
          obtain ⟨hne, hdiv⟩ := intToBitVec_udiv it hok hl hr hr0'
          refine ⟨hra ▸ hne, hk _ ⟨hrep, ?_⟩⟩
          rw [arg_var_val]
          rw [hla, hra, hdiv]
        · cases heval
  | Rem =>
      dsimp only [CoreBinOpOk] at hok
      dsimp only [evalIntBinOp] at heval
      split at heval
      · cases heval
      · rename_i hr0
        have hr0' : r ≠ 0 := by simpa [beq_iff_eq] using hr0
        split at heval
        · rename_i hrep; cases heval
          dsimp only [emitIntBinOp]; rw [hok]
          apply letOp2_wp
          dsimp only [OpCode.wp]
          obtain ⟨hne, hrem⟩ := intToBitVec_urem it hok hl hr hr0'
          have hrepRem : it.canRepresent (SpecInt.tmod l r) = true := by
            obtain ⟨hll, hlh, _⟩ := intToBitVec_toNat_unsigned it l hok hl
            obtain ⟨hrl, _, _⟩ := intToBitVec_toNat_unsigned it r hok hr
            have htmod : SpecInt.tmod l r = ((l.toNat % r.toNat : Nat) : Int) := by
              unfold SpecInt.tmod
              rw [← Int.toNat_of_nonneg hll, ← Int.toNat_of_nonneg hrl]; rfl
            rw [htmod]
            unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds
            rw [hok]
            have hnz : it.size.isZero = false := by
              unfold Size.isZero; rcases hsz with h | h | h | h <;> simp [h]
            simp only [hnz, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
              beq_iff_eq]
            have hlt : l.toNat % r.toNat < 2 ^ (it.size.raw * 8) :=
              Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
            change _ = ((l.toNat % r.toNat : Nat) : Int) % Int.ofNat (2 ^ (it.size.raw * 8))
            rw [Int.ofNat_eq_natCast, ← Int.natCast_emod, Nat.mod_eq_of_lt hlt]
          refine ⟨hra ▸ hne, hk _ ⟨hrepRem, ?_⟩⟩
          rw [arg_var_val]
          rw [hla, hra, hrem]
        · cases heval
  | Shl | ShlUnchecked | Shr | ShrUnchecked | BitAnd | BitOr | BitXor => exact hok.elim

/-! ## 3. Closed Block-Label Lookup, `parseFn` Properties & `compileSwitchCases_wp` -/

private theorem mapM_findLocalIdx_props {locs : List (LocalName × STy)} :
    ∀ {argNms : List LocalName} {argIdxs : List (Nat × STy)},
      argNms.mapM (fun nm => findLocalIdx locs nm) = some argIdxs →
      argNms.length = argIdxs.length ∧
      ∀ i (h1 : i < argNms.length) (h2 : i < argIdxs.length),
        findLocalIdx locs argNms[i] = some argIdxs[i]
  | [], argIdxs, h => by simp at h; subst h; exact ⟨rfl, fun _ h1 => nomatch h1⟩
  | nm :: rest, argIdxs, h => by
      rw [List.mapM_cons] at h
      cases h1 : findLocalIdx locs nm with
      | none => rw [h1] at h; cases h
      | some p =>
          rw [h1] at h
          cases h2 : rest.mapM (fun nm => findLocalIdx locs nm) with
          | none => rw [h2] at h; cases h
          | some ps =>
              rw [h2] at h; cases h
              obtain ⟨hlen, hmatch⟩ := mapM_findLocalIdx_props h2
              refine ⟨congrArg Nat.succ hlen, fun i hi1 hi2 => ?_⟩
              cases i with
              | zero => exact h1
              | succ k => exact hmatch k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

/-- Automatically derive `args`/`ret`/`start` lookup invariants from `parseFn sym fn = some pf`. -/
theorem parseFn_props {sym : Sym} {fn : Function} {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf) :
    pf.fn = fn ∧
    pf.fn.args.length = pf.argIdxs.length ∧
    (∀ i (h1 : i < pf.fn.args.length) (h2 : i < pf.argIdxs.length),
      findLocalIdx pf.localEntries pf.fn.args[i] = some pf.argIdxs[i]) ∧
    findLocalIdx pf.localEntries pf.fn.ret = some (pf.retIdx, pf.retSTy) ∧
    findBbIdx pf.bbEntries pf.fn.start = some pf.startBbIdx := by
  unfold parseFn at hparse
  cases hlocs : fn.locals.entries.mapM (fun (nm, ty) => do let s ← STy.ofTy ty; some (nm, s)) with
  | none => rw [hlocs] at hparse; cases hparse
  | some localEntries =>
      rw [hlocs] at hparse
      simp only [Bind.bind, Option.bind] at hparse
      cases hargs : fn.args.mapM (fun nm => findLocalIdx localEntries nm) with
      | none => rw [hargs] at hparse; cases hparse
      | some argIdxs =>
          rw [hargs] at hparse
          cases hret : findLocalIdx localEntries fn.ret with
          | none => rw [hret] at hparse; cases hparse
          | some retPair =>
              rw [hret] at hparse
              rcases retPair with ⟨retIdx, retSTy⟩
              cases hstart : findBbIdx fn.blocks.entries fn.start with
              | none => rw [hstart] at hparse; cases hparse
              | some startBbIdx =>
                  rw [hstart] at hparse; cases hparse
                  obtain ⟨hlen, hmatch⟩ := mapM_findLocalIdx_props hargs
                  exact ⟨rfl, hlen, hmatch, hret, hstart⟩

theorem closed_lookupRepLabel {Γ : Env} (sigs : FnSigEnv) (pf : ParsedFn)
    {Q : Post pf.retSTy.flatTys} {X : XPost}
    (labels : Tup Cont (repSig (flatTysList pf.localSTys) pf.bbEntries.length)) :
    ∀ (bbs : List (BbName × BasicBlock)) (Js : Tup Cont (repSig (flatTysList pf.localSTys)
      bbs.length))
      (idx : Nat) (nm : BbName) (blk : BasicBlock),
      Closed Γ Q X (compileBlocks sigs pf labels bbs) Js →
      bbs[idx]? = some (nm, blk) →
      ∃ lbl, lookupRepLabel Js idx = some lbl ∧
        ∀ xs m,
          LeanQbe.T.wp Γ Q X
            (compileStmts pf (SEnv.ofTup pf.localSTys xs) blk.statements
              fun env' => compileTerm sigs pf labels env' blk.terminator) m →
          lbl xs m
  | [], (), _, _, _, _, hget => by simp at hget
  | (nm0, blk0) :: rest, (j0, js), 0, nm, blk, hcl, hget => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      rcases hget with ⟨rfl, rfl⟩
      dsimp only [compileBlocks, Closed] at hcl
      exact ⟨j0, rfl, hcl.1⟩
  | _ :: rest, (_, js), idx + 1, nm, blk, hcl, hget => by
      simp only [List.getElem?_cons_succ] at hget
      dsimp only [compileBlocks, Closed] at hcl
      exact closed_lookupRepLabel sigs pf labels rest js idx nm blk hcl.2 hget

theorem findBbIdx_getElem {bbs : List (BbName × BasicBlock)} {nm : BbName} {idx : Nat}
    (h : findBbIdx bbs nm = some idx) :
    ∃ blk, bbs[idx]? = some (nm, blk) := by
  unfold findBbIdx at h
  have go : ∀ (k : Nat) (xs : List (BbName × BasicBlock)),
      findBbIdx.go nm k xs = some idx →
      k ≤ idx ∧ ∃ blk, xs[idx - k]? = some (nm, blk) := by
    intro k xs
    induction xs generalizing k with
    | nil => intro hgo; simp [findBbIdx.go] at hgo
    | cons hd tl ih =>
        intro hgo
        rcases hd with ⟨k', blk'⟩
        dsimp only [findBbIdx.go] at hgo
        by_cases heq : (k' == nm) = true
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hgo
          subst hgo
          have hk' : k' = nm := by
            rcases k' with ⟨⟨r1⟩⟩; rcases nm with ⟨⟨r2⟩⟩
            have : (r1 == r2) = true := heq
            have : r1 = r2 := beq_iff_eq.mp this
            subst this; rfl
          subst hk'
          exact ⟨Nat.le_refl k, blk', by simp⟩
        · simp only [heq] at hgo
          obtain ⟨hle, blk, hget⟩ := ih (k + 1) hgo
          refine ⟨by omega, blk, ?_⟩
          have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact hget
  simpa using (go 0 bbs h).2

/-- Helper: `compileSwitchCases` dispatches to the matching case target or `fallback`. -/
theorem compileSwitchCases_wp {Γ : Env} {rs : List QTy} {Q : Post rs} {X : XPost}
    (pf : ParsedFn)
    (labels : Tup Cont (repSig (flatTysList pf.localSTys) pf.bbEntries.length))
    (env : SEnv QVal pf.localSTys) (km : Mem 64)
    {it : IntType}
    (hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8)
    {dv : Arg QVal (.bits (it.size.raw * 8))} {key : Int}
    (hrep : it.canRepresent key = true) (hdv : dv.val = intToBitVec it key)
    (fallback : BbName) :
    ∀ (cases : List (Int × BbName)),
      (∀ k' tgt', (k', tgt') ∈ cases → it.canRepresent k' = true) →
      (let target := match cases.find? (fun (ek, _) => compare ek key == .eq) with
                     | some (_, bb) => bb
                     | none => fallback
       ∃ idx lbl, findBbIdx pf.bbEntries target = some idx ∧
         lookupRepLabel labels idx = some lbl ∧ lbl (vals env.toTup) km) →
      LeanQbe.T.wp Γ Q X (compileSwitchCases pf labels env dv fallback cases) km
  | [], _, htarget => by
      dsimp only [compileSwitchCases]
      dsimp only [List.find?] at htarget
      obtain ⟨idx, lbl, hidx, hlbl, hcont⟩ := htarget
      rw [hidx]; dsimp only; rw [hlbl]; dsimp only
      exact hcont
  | (k0, t0) :: rest, hreps, htarget => by
      dsimp only [compileSwitchCases]
      apply letOp2_wp
      dsimp only [OpCode.wp, LeanQbe.T.liftCmp, LeanQbe.T.Ty.hasFloat, LeanQbe.T.wp,
        Bool.false_eq_true, ↓reduceIte]
      have hk0_rep : it.canRepresent k0 = true := hreps k0 t0 (List.mem_cons_self ..)
      have hcmp : CmpOp.evalBits .eq dv.val (intToBitVec it k0) = (key == k0) := by
        rw [hdv]
        have := cmp_relOp_eq hsz .Eq hrep hk0_rep
        simpa [relOpToCmpOp, evalRelOp] using this
      have hcmp_ord : (compare k0 key == .eq) = (key == k0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, compare, compareOfLessAndEq]
        by_cases hlt : k0 < key
        · simp only [hlt, ↓reduceIte]; constructor <;> intro h <;> (try cases h) <;> omega
        · by_cases heq : k0 = key
          · subst heq; simp
          · simp only [hlt, heq, ↓reduceIte]; constructor <;> intro h <;> (try cases h) <;> omega
      change (CmpOp.evalBits .eq dv.val (intToBitVec it k0) = true → _) ∧
             (CmpOp.evalBits .eq dv.val (intToBitVec it k0) = false → _)
      rw [hcmp]
      constructor
      · intro heq
        have heq' : (compare k0 key == .eq) = true := hcmp_ord.trans heq
        dsimp only [List.find?] at htarget
        rw [heq'] at htarget
        obtain ⟨idx, lbl, hidx, hlbl, hcont⟩ := htarget
        rw [hidx]; dsimp only; rw [hlbl]; dsimp only
        exact hcont
      · intro hne
        have hne' : (compare k0 key == .eq) = false := hcmp_ord.trans hne
        dsimp only [List.find?] at htarget
        rw [hne'] at htarget
        exact compileSwitchCases_wp pf labels env km hsz hrep hdv fallback rest
          (fun k' t' hm => hreps k' t' (List.mem_cons_of_mem _ hm)) htarget

end

end LeanQbe.T.Frontend.MiniRustSpec
