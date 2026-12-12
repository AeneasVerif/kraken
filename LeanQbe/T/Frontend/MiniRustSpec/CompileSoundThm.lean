/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSoundMain

/-!
# End-to-End Function Compiler Soundness (`MiniRustSpec.CompileSoundThm`)

Proves end-to-end demonic refinement from promoted-local `RegFuncWp` over upstream
`MiniRust.Function` (`Upstream/Lang/Syntax.lean`, gated by `CoreFnOk`) to `LeanQbe.T`
(`<= std3`, `0` sorry, `0` axiom):
- **`inferCoreExprTy_eval`**: static type soundness of `inferCoreExprTy` with respect to
  `regEvalVal` and scalar `STy.ofTy` classification.
- **`compileExprAux_val_wp`**: expression refinement driven by `inferCoreExprTy` for scalar
  constants, locals, unary `Neg`, `Transmute(bool -> 1-byte Int)`, binary arithmetic
  (`Add`/`Sub`/`Mul`/unsigned `Div`/`DivExact`/`Rem`), and comparisons (`RelOp`).
- **`compileStmt_wp`**: statement refinement for `StorageLive`, `StorageDead`,
  `Validate (.Local _)`, `PlaceMention (.Local _)`, `Deinit (.Local _)`, and `Assign (.Local _)`.
- **`compileParsedBody_sound`** & **`compileFunc_sound`**: full Knaster-Tarski refinement
  from `RegFuncWp` to `LeanQbe.T.Func.wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr MiniRust
open LeanQbe.T (Arg Tup Sym CmpOp OpCode Expr Fn Func Env Cont Post XPost vals i64)

/-! ## 1. `Ty.beq` & `STy.ofTy` Congruence Helpers -/

private theorem sty_ofTy_of_beq_unitTy {ty : Ty} (h : (ty == MiniRust.unitTy) = true) :
    STy.ofTy ty = some .unit := by
  rw [(ty_beq_unit_iff ty).mp h]; rfl

private theorem layoutStrategy_metaKind_none_congr :
    ∀ {l1 l2 : LayoutStrategy}, (l1 == l2) = true →
      (l1.metaKind == .None) = (l2.metaKind == .None)
  | .Sized _ _, .Sized _ _, _ => rfl
  | .Slice _ _, .Slice _ _, _ => rfl
  | .TraitObject _, .TraitObject _, _ => rfl
  | .Tuple h1 t1, .Tuple h2 t2, h => by
      have ht : (t1 == t2) = true := by
        cases hc : (t1 == t2)
        · have hf : (LayoutStrategy.Tuple h1 t1 == LayoutStrategy.Tuple h2 t2) = false := by
            show instBEqLayoutStrategy.beq _ _ = false
            dsimp only [instBEqLayoutStrategy.beq]
            cases (h1 == h2)
            · rfl
            · exact hc
          rw [hf] at h; cases h
        · rfl
      exact @layoutStrategy_metaKind_none_congr t1 t2 ht
  | .Sized _ _, .Slice _ _, h | .Sized _ _, .TraitObject _, h | .Sized _ _, .Tuple _ _, h
  | .Slice _ _, .Sized _ _, h | .Slice _ _, .TraitObject _, h | .Slice _ _, .Tuple _ _, h
  | .TraitObject _, .Sized _ _, h | .TraitObject _, .Slice _ _, h
  | .TraitObject _, .Tuple _ _, h
  | .Tuple _ _, .Sized _ _, h | .Tuple _ _, .Slice _ _, h
  | .Tuple _ _, .TraitObject _, h => by cases h

private theorem pointeeInfo_layout_beq {p1 p2 : PointeeInfo} (h : (p1 == p2) = true) :
    (p1.layout == p2.layout) = true := by
  rcases p1 with ⟨l1, i1, u1, f1, up1⟩
  rcases p2 with ⟨l2, i2, u2, f2, up2⟩
  dsimp only
  cases hl : (l1 == l2)
  · have hf : (PointeeInfo.mk l1 i1 u1 f1 up1 == PointeeInfo.mk l2 i2 u2 f2 up2) = false := by
      change ((l1 == l2) && _) = false
      rw [hl]; rfl
    rw [hf] at h; cases h
  · rfl

private theorem ptrType_metaKind_none_congr {a b : PtrType} (h : (a == b) = true) :
    (a.metaKind == .None) = (b.metaKind == .None) := by
  cases a <;> cases b <;> try cases h
  · rename_i m1 p1 m2 p2
    have hp : (p1 == p2) = true := by
      cases hc : (p1 == p2)
      · have hf : (PtrType.Ref m1 p1 == PtrType.Ref m2 p2) = false := by
          change ((m1 == m2) && (p1 == p2)) = false
          rw [hc]; exact Bool.and_false _
        rw [hf] at h; cases h
      · rfl
    exact layoutStrategy_metaKind_none_congr (pointeeInfo_layout_beq hp)
  · exact layoutStrategy_metaKind_none_congr (pointeeInfo_layout_beq h)
  · rename_i mk1 mk2
    cases mk1 <;> cases mk2 <;> first | rfl | cases h
  · rfl
  · rfl

private theorem tupleHeadLayout_beq_unit_congr {l1 l2 : TupleHeadLayout}
    (h : (l1 == l2) = true) :
    (l1 == ⟨Size.ZERO, Align.ONE, none⟩) = (l2 == ⟨Size.ZERO, Align.ONE, none⟩) := by
  rcases l1 with ⟨⟨e1⟩, ⟨a1⟩, p1⟩
  rcases l2 with ⟨⟨e2⟩, ⟨a2⟩, p2⟩
  cases p1 <;> cases p2
  · change ((e1 == e2) && (a1 == a2) && true) = true at h
    simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · change ((e1 == e2) && (a1 == a2) && false) = true at h
    rw [Bool.and_false] at h; cases h
  · change ((e1 == e2) && (a1 == a2) && false) = true at h
    rw [Bool.and_false] at h; cases h
  · change (_ && false) = (_ && false)
    rw [Bool.and_false, Bool.and_false]

private theorem sty_ofTy_eq_of_beq :
    ∀ (t1 t2 : Ty), (t1 == t2) = true → STy.ofTy t1 = STy.ofTy t2
  | .Int a, t2, h => by
      change MiniRust.Ty.beq _ t2 = true at h
      cases t2 <;> unfold MiniRust.Ty.beq at h <;> try cases h
      rename_i b
      rw [(intType_beq_iff a b).mp h]
  | .Bool, t2, h => by
      change MiniRust.Ty.beq _ t2 = true at h
      cases t2 <;> unfold MiniRust.Ty.beq at h <;> first | rfl | cases h
  | .Ptr a, t2, h => by
      change MiniRust.Ty.beq _ t2 = true at h
      cases t2 <;> unfold MiniRust.Ty.beq at h <;> try cases h
      rename_i b
      change (if a.metaKind == .None then some STy.ptr else none) =
        (if b.metaKind == .None then some STy.ptr else none)
      rw [ptrType_metaKind_none_congr h]
  | .PatternedPrim i1 _, t2, h => by
      change MiniRust.Ty.beq _ t2 = true at h
      cases t2 <;> unfold MiniRust.Ty.beq at h <;> try cases h
      rename_i i2 _
      simp only [Bool.and_eq_true] at h
      exact sty_ofTy_eq_of_beq i1 i2 h.1
  | .Tuple f1 l1 u1, t2, h => by
      change MiniRust.Ty.beq _ t2 = true at h
      cases t2 <;> unfold MiniRust.Ty.beq at h <;> try cases h
      rename_i f2 l2 u2
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨hf, hl⟩, hu⟩
      cases f1 <;> cases f2
      · cases u1 <;> cases u2
        · change (if l1 == ⟨Size.ZERO, Align.ONE, none⟩ then some STy.unit else none) =
            (if l2 == ⟨Size.ZERO, Align.ONE, none⟩ then some STy.unit else none)
          rw [tupleHeadLayout_beq_unit_congr hl]
        · unfold MiniRust.Ty.beqOpt at hu; cases hu
        · unfold MiniRust.Ty.beqOpt at hu; cases hu
        · rfl
      · unfold MiniRust.Ty.beqFields at hf; cases hf
      · unfold MiniRust.Ty.beqFields at hf; cases hf
      · rfl
  | .Array _ _, t2, h | .Slice _, t2, h | .Union _ _ _ _, t2, h
  | .Enum _ _ _ _ _, t2, h | .TraitObject _, t2, h => by
      change MiniRust.Ty.beq _ t2 = true at h
      cases t2 <;> unfold MiniRust.Ty.beq at h <;> first | rfl | cases h

/-! ## 2. Clean `RegEnvRel` Preservation Under Local Updates -/

private theorem regEnvRel_empty (pf : ParsedFn) (qEnv : SEnv QVal pf.localSTys) :
    RegEnvRel pf SpecMap.empty qEnv := by
  intro _ _ _ _ _ hv; cases hv

private theorem regEnvRel_insert_none {pf : ParsedFn}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {qEnv : SEnv QVal pf.localSTys}
    (h : RegEnvRel pf locals qEnv) (nm : LocalName) :
    RegEnvRel pf (locals.insertOnly nm none) qEnv := by
  intro nm' idx s hidx v hv
  by_cases heq : nm' = nm
  · subst heq; rw [specMap_get_insertOnly_eq] at hv; cases hv
  · rw [specMap_get_insertOnly_ne _ heq] at hv
    exact h nm' idx s hidx v hv

private theorem regEnvRel_insert_initLocalVal {pf : ParsedFn}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {qEnv : SEnv QVal pf.localSTys}
    (h : RegEnvRel pf locals qEnv)
    {nm : LocalName} {ty : Ty} {idx : Nat} {s : STy}
    (hidx : findLocalIdx pf.localEntries nm = some (idx, s))
    (hsty : STy.ofTy ty = some s) :
    RegEnvRel pf (locals.insertOnly nm (initLocalVal ty)) qEnv := by
  unfold initLocalVal
  by_cases hu : (ty == MiniRust.unitTy) = true
  · simp only [hu, ↓reduceIte]
    have hs : s = .unit := Option.some.inj (hsty.symm.trans (sty_ofTy_of_beq_unitTy hu))
    subst hs
    intro nm' idx' s' hidx' v' hv'
    by_cases heq : nm' = nm
    · subst heq
      rw [hidx] at hidx'; cases hidx'
      rw [specMap_get_insertOnly_eq] at hv'; cases hv'
      obtain ⟨sv, hget⟩ := findLocalIdx_senv_get qEnv hidx
      cases sv with
      | unit => exact ⟨.unit, hget, trivial⟩
    · rw [specMap_get_insertOnly_ne _ heq] at hv'
      exact h nm' idx' s' hidx' v' hv'
  · have huf : (ty == MiniRust.unitTy) = false := Bool.eq_false_iff.mpr hu
    simp only [huf, Bool.false_eq_true, ↓reduceIte]
    exact regEnvRel_insert_none h nm

private theorem regEnvRel_remove {pf : ParsedFn}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {qEnv : SEnv QVal pf.localSTys}
    (hs : LocalKeysSorted locals)
    (h : RegEnvRel pf locals qEnv) (nm : LocalName) :
    RegEnvRel pf (locals.remove nm).2 qEnv := by
  intro nm' idx s hidx v hv
  exact h nm' idx s hidx v (specMap_get_remove_sub hs nm nm' (some v) hv)

private theorem regEnvRel_assign_local {pf : ParsedFn}
    {locals : SpecMap LocalName (Option (Value BasicProv))}
    {qEnv : SEnv QVal pf.localSTys}
    (h : RegEnvRel pf locals qEnv)
    {nm : LocalName} {idx : Nat} {s : STy}
    (hidx : findLocalIdx pf.localEntries nm = some (idx, s))
    {v : Value BasicProv} {sv : SVal QVal s} (hv : ValRel s v sv.eval) :
    RegEnvRel pf (locals.insertOnly nm (some v)) (qEnv.set idx sv) := by
  intro nm' idx' s' hidx' v' hv'
  by_cases heq : nm' = nm
  · subst heq
    rw [hidx] at hidx'; cases hidx'
    rw [specMap_get_insertOnly_eq] at hv'; cases hv'
    have hloc : pf.localSTys[idx]? = some s := findLocalIdx_getElem_localSTys hidx
    exact ⟨sv, senv_get_set_eq qEnv idx sv hloc, hv⟩
  · rw [specMap_get_insertOnly_ne _ heq] at hv'
    obtain ⟨sv', hget', hval'⟩ := h nm' idx' s' hidx' v' hv'
    have hne_idx : idx ≠ idx' := by
      intro hEq; subst hEq
      exact heq (findLocalIdx_inj hidx' hidx).1
    exact ⟨sv', (senv_get_set_ne qEnv sv hne_idx).trans hget', hval'⟩

/-! ## 3. Core Expression Refinement (`inferCoreExprTy_eval` & `compileExprAux_val_wp`) -/

private theorem transmute_bool_int1_ok (dst : IntType) (h1 : dst.size.raw = 1) (b : Bool) :
    dst.canRepresent (if b then 1 else 0) = true ∧
    BitVec.ofNat (dst.size.raw * 8) b.toNat = intToBitVec dst (if b then 1 else 0) := by
  rcases dst with ⟨sg, ⟨sz⟩⟩
  dsimp only at h1; subst h1
  cases sg <;> cases b <;> decide

private theorem relOpToCmpOp?_isSome {rop : RelOp} (h : (rop == .Cmp) = false)
    (s : Signedness) : ∃ cop, relOpToCmpOp? rop s = some cop := by
  cases rop <;> cases s <;> first | exact ⟨_, rfl⟩ | cases h

private theorem compileUnOpVal_neg_wp {Γ : Env} {rs : List QTy} {Q : Post rs} {X : XPost}
    {km : Mem 64} {it : IntType}
    {hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8}
    {v : Int} {sv : SVal QVal (.int it hsz)} (hsv : ValRel (.int it hsz) (.Int v) sv.eval)
    {k : Sum (Arg QVal i64 × Ty) ((s' : STy) × SVal QVal s') → Expr QVal Cont rs}
    (hk : ∀ sv' : SVal QVal (.int it hsz),
      ValRel (.int it hsz) (.Int (it.bringInBounds (-v))) sv'.eval →
      LeanQbe.T.wp Γ Q X (k (.inr ⟨.int it hsz, sv'⟩)) km) :
    LeanQbe.T.wp Γ Q X
      (compileUnOpVal (.Int .Neg) sv fun s' r => k (.inr ⟨s', r⟩)) km := by
  cases sv with
  | int _ a =>
      rcases hsv with ⟨_, ha⟩
      dsimp only [compileUnOpVal, emitIntUnOp]
      apply letOp1_wp
      dsimp only [OpCode.wp, LeanQbe.T.lift1, LeanQbe.T.Ty.hasFloat]
      refine hk (.int hsz (.var (-a.val))) ⟨canRepresent_bringInBounds it (-v) hsz, ?_⟩
      change -a.val = intToBitVec it (it.bringInBounds (-v))
      rw [ha, intToBitVec_bringInBounds it (-v) hsz, intToBitVec_neg]

private theorem compileUnOpVal_transmute_int_wp {Γ : Env} {rs : List QTy} {Q : Post rs}
    {X : XPost} {km : Mem 64} {dst : IntType} (h1 : dst.size.raw = 1)
    {b : Bool} {sv : SVal QVal .bool} (hsv : ValRel .bool (.Bool b) sv.eval)
    {k : Sum (Arg QVal i64 × Ty) ((s' : STy) × SVal QVal s') → Expr QVal Cont rs}
    (hk : ∀ sv' : SVal QVal (.int dst (Or.inl h1)),
      ValRel (.int dst (Or.inl h1)) (.Int (if b then 1 else 0)) sv'.eval →
      LeanQbe.T.wp Γ Q X (k (.inr ⟨.int dst (Or.inl h1), sv'⟩)) km) :
    LeanQbe.T.wp Γ Q X
      (compileUnOpVal (.Cast (.Transmute (.Int dst))) sv fun s' r => k (.inr ⟨s', r⟩)) km := by
  cases sv with
  | bool ba =>
      dsimp only [compileUnOpVal]
      simp only [h1, ↓reduceDIte]
      apply letOp1_wp
      dsimp only [OpCode.wp]
      have htb := transmute_bool_int1_ok dst h1 b
      have hba : ba.val = b := hsv
      rw [hba]
      exact hk (.int (Or.inl h1) (.var _)) htb

private theorem compileRelBinOp_int_wp {Γ : Env} {rs : List QTy} {Q : Post rs} {X : XPost}
    {km : Mem 64} {rop : RelOp} {cop : CmpOp} {it : IntType}
    {hsz : it.size.raw = 1 ∨ it.size.raw = 2 ∨ it.size.raw = 4 ∨ it.size.raw = 8}
    (hcop : relOpToCmpOp? rop it.signed = some cop)
    {li ri : Int} {b : Bool} (hb : evalPureRelOp rop li ri = some b)
    {lsv rsv : SVal QVal (.int it hsz)}
    (hlsv : ValRel (.int it hsz) (.Int li) lsv.eval)
    (hrsv : ValRel (.int it hsz) (.Int ri) rsv.eval)
    {k : Sum (Arg QVal i64 × Ty) ((s' : STy) × SVal QVal s') → Expr QVal Cont rs}
    (hk : ∀ sv : SVal QVal .bool, ValRel .bool (.Bool b) sv.eval →
      LeanQbe.T.wp Γ Q X (k (.inr ⟨.bool, sv⟩)) km) :
    LeanQbe.T.wp Γ Q X
      (compileBinOpVal (.Rel rop) lsv rsv fun s' r => k (.inr ⟨s', r⟩)) km := by
  cases lsv with
  | int _ la =>
      cases rsv with
      | int _ ra =>
          rcases hlsv with ⟨hlrep, hla⟩
          rcases hrsv with ⟨hrrep, hra⟩
          dsimp only [compileBinOpVal]
          simp only [↓reduceDIte]
          rw [hcop]
          apply letOp2_wp
          dsimp only [OpCode.wp, LeanQbe.T.liftCmp, LeanQbe.T.Ty.hasFloat,
            Bool.false_eq_true, ↓reduceIte]
          refine hk (.bool (.var _)) ?_
          change CmpOp.evalBits cop la.val ra.val = b
          rw [hla, hra]
          exact cmp_relOp_eq hsz hcop hb hlrep hrrep

private theorem compileRelBinOp_ptr_wp {Γ : Env} {rs : List QTy} {Q : Post rs} {X : XPost}
    {km : Mem 64} {rop : RelOp} {cop : CmpOp}
    (hcop : relOpToCmpOp? rop .Unsigned = some cop)
    {lp rp : Pointer BasicProv} {b : Bool}
    (hb : evalPureRelOp rop lp.thin_pointer.addr rp.thin_pointer.addr = some b)
    {lsv rsv : SVal QVal .ptr}
    (hlsv : ValRel .ptr (.Ptr lp) lsv.eval)
    (hrsv : ValRel .ptr (.Ptr rp) rsv.eval)
    {k : Sum (Arg QVal i64 × Ty) ((s' : STy) × SVal QVal s') → Expr QVal Cont rs}
    (hk : ∀ sv : SVal QVal .bool, ValRel .bool (.Bool b) sv.eval →
      LeanQbe.T.wp Γ Q X (k (.inr ⟨.bool, sv⟩)) km) :
    LeanQbe.T.wp Γ Q X
      (compileBinOpVal (.Rel rop) lsv rsv fun s' r => k (.inr ⟨s', r⟩)) km := by
  cases lsv with
  | ptr la =>
      cases rsv with
      | ptr ra =>
          rcases hlsv with ⟨_, hlinb, hla⟩
          rcases hrsv with ⟨_, hrinb, hra⟩
          dsimp only [compileBinOpVal]
          rw [hcop]
          apply letOp2_wp
          dsimp only [OpCode.wp, LeanQbe.T.liftCmp, LeanQbe.T.Ty.hasFloat,
            Bool.false_eq_true, ↓reduceIte]
          refine hk (.bool (.var _)) ?_
          change CmpOp.evalBits cop la.val ra.val = b
          rw [hla, hra]
          exact cmp_relOp_ptr_eq hcop hb hlinb hrinb

private theorem compileExprAux_val_typed_wp {Γ : Env} {rs : List QTy} {Q : Post rs} {X : XPost}
    {pf : ParsedFn} {locals : SpecMap LocalName (Option (Value BasicProv))}
    {qEnv : SEnv QVal pf.localSTys} {km : Mem 64}
    (hlocs : ∀ nm ty, pf.fn.locals.get nm = some ty →
      ∃ idx s, findLocalIdx pf.localEntries nm = some (idx, s) ∧ STy.ofTy ty = some s)
    (henv : RegEnvRel pf locals qEnv)
    {fuel : Nat} {ve : ValueExpr} {exprTy : Ty}
    (ht : CoreExprTyped pf.fn fuel ve exprTy) :
    ∀ {tv : TypedValue},
      regEvalVal pf.fn locals ve = some tv →
      tv.ty = exprTy ∧
      (∃ s, STy.ofTy exprTy = some s) ∧
      ∀ {s : STy},
        STy.ofTy exprTy = some s →
        ∀ {k : Sum (Arg QVal i64 × Ty) ((s' : STy) × SVal QVal s') → Expr QVal Cont rs},
          (∀ sv : SVal QVal s, ValRel s tv.val sv.eval →
            LeanQbe.T.wp Γ Q X (k (.inr ⟨s, sv⟩)) km) →
          LeanQbe.T.wp Γ Q X (compileExprAux pf qEnv fuel (.inr ve) k) km := by
  induction ht with
  | @constInt _ i it hsz hrep =>
      intro tv heval
      rw [regEvalVal_const_int hrep] at heval; injection heval with htv; subst htv
      have hsty0 : STy.ofTy (.Int it) = some (.int it hsz) := by
        dsimp only [STy.ofTy]
        rcases hsz with h | h | h | h <;> simp [h]
      refine ⟨rfl, ⟨.int it hsz, hsty0⟩, fun {s} hsty {k} hk => ?_⟩
      obtain ⟨hsz', rfl⟩ := sty_ofTy_int_inv hsty
      dsimp only [compileExprAux]; rw [hsty]
      exact hk (.int hsz' (.imm (intToBitVec it i))) ⟨hrep, rfl⟩
  | constBool b =>
      intro tv heval; injection heval with htv; subst htv
      refine ⟨rfl, ⟨.bool, rfl⟩, fun {s} hsty {k} hk => ?_⟩
      cases hsty; exact hk (.bool (.imm b)) rfl
  | @constPtr _ addr hinb =>
      intro tv heval
      have hraw : (PtrType.Raw .None == PtrType.Raw .None) = true := rfl
      dsimp only [regEvalVal] at heval; rw [hraw, hinb] at heval
      injection heval with htv; subst htv
      refine ⟨rfl, ⟨.ptr, rfl⟩, fun {s} hsty {k} hk => ?_⟩
      cases hsty
      exact hk (.ptr (.imm (BitVec.ofNat 64 addr.toNat))) ⟨rfl, hinb, rfl⟩
  | unitTuple =>
      intro tv heval
      dsimp only [regEvalVal] at heval; rw [ty_beq_unit] at heval
      injection heval with htv; subst htv
      have hs0 : STy.ofTy MiniRust.unitTy = some .unit := rfl
      refine ⟨rfl, ⟨.unit, hs0⟩, fun {s} hsty {k} hk => ?_⟩
      rw [hs0] at hsty; cases hsty
      dsimp only [compileExprAux]; rw [hs0]; exact hk .unit trivial
  | @loadLocal _ nm exprTy hty =>
      intro tv heval
      dsimp only [regEvalVal, Bind.bind, Option.bind] at heval; rw [hty] at heval
      cases hloc : locals.get nm <;> rw [hloc] at heval
      · cases heval
      · rename_i optV; cases optV with
        | none => cases heval
        | some v0 =>
            injection heval with htv; subst htv
            obtain ⟨idx, s0, hidx, hs0⟩ := hlocs nm exprTy hty
            refine ⟨rfl, ⟨s0, hs0⟩, fun {s} hsty {k} hk => ?_⟩
            rw [hs0] at hsty; cases hsty
            obtain ⟨sv, hget, hval⟩ := henv nm idx _ hidx v0 hloc
            dsimp only [compileExprAux]; rw [hidx]; dsimp only; rw [hget]
            exact hk sv hval
  | @intNeg _ arg it _ ih =>
      intro tv heval
      dsimp only [regEvalVal, Bind.bind, Option.bind] at heval
      cases ha : regEvalVal pf.fn locals arg <;> rw [ha] at heval
      · cases heval
      · rename_i atv; obtain ⟨haty, hexS, hwpA⟩ := ih ha
        rcases atv with ⟨av, aty⟩; dsimp only at haty; subst haty
        cases av with
        | Int v =>
            injection heval with htv; subst htv
            refine ⟨rfl, hexS, fun {s} hsty {k} hk => ?_⟩
            obtain ⟨_, rfl⟩ := sty_ofTy_int_inv hsty
            dsimp only [compileExprAux]
            exact hwpA hsty fun sv hsv => compileUnOpVal_neg_wp hsv hk
        | _ => exact nomatch heval
  | @transmuteBool _ arg dst h1 _ ih =>
      intro tv heval
      dsimp only [regEvalVal, Bind.bind, Option.bind] at heval
      cases ha : regEvalVal pf.fn locals arg <;> rw [ha] at heval
      · cases heval
      · rename_i atv; obtain ⟨haty, _, hwpA⟩ := ih ha
        rcases atv with ⟨av, aty⟩; dsimp only at haty; subst haty
        cases av with
        | Bool b =>
            have hsz1 : (dst.size.raw == 1) = true := beq_iff_eq.mpr h1
            rw [hsz1] at heval; injection heval with htv; subst htv
            have hstyD : STy.ofTy (.Int dst) = some (.int dst (Or.inl h1)) := by
              dsimp only [STy.ofTy]; simp [h1]
            refine ⟨rfl, ⟨.int dst (Or.inl h1), hstyD⟩, fun {s} hsty {k} hk => ?_⟩
            obtain ⟨_, rfl⟩ := sty_ofTy_int_inv hsty
            dsimp only [compileExprAux]
            exact hwpA (s := .bool) rfl fun sv hsv => compileUnOpVal_transmute_int_wp h1 hsv hk
        | _ => exact nomatch heval
  | @binInt _ iop lhs rhs it halw _ _ ihl ihr =>
      intro tv heval
      dsimp only [regEvalVal, Bind.bind, Option.bind] at heval
      cases hl : regEvalVal pf.fn locals lhs <;> rw [hl] at heval
      · cases heval
      · rename_i ltv
        cases hr : regEvalVal pf.fn locals rhs <;> rw [hr] at heval
        · cases heval
        · rename_i rtv
          obtain ⟨hlty, hexS, hwpL⟩ := ihl hl
          obtain ⟨hrty, _, hwpR⟩ := ihr hr
          rcases ltv with ⟨lv, lty⟩; rcases rtv with ⟨rv, rty⟩
          dsimp only at hlty hrty; subst hlty hrty
          cases lv with
          | Int li =>
              cases rv with
              | Int ri =>
                  dsimp only at heval
                  rw [(intType_beq_iff it it).mpr rfl] at heval
                  simp only [↓reduceIte] at heval
                  cases hres : evalPureIntBinOp iop it li ri <;> rw [hres] at heval
                  · cases heval
                  · injection heval with htv; subst htv
                    refine ⟨rfl, hexS, fun {s} hsty {k} hk => ?_⟩
                    obtain ⟨hsz, rfl⟩ := sty_ofTy_int_inv hsty
                    dsimp only [compileExprAux]
                    refine hwpL hsty fun lsv hlsv => hwpR hsty fun rsv hrsv => ?_
                    cases lsv with
                    | int _ la =>
                        cases rsv with
                        | int _ ra =>
                            dsimp only [compileBinOpVal]; simp only [↓reduceDIte]
                            exact emitIntBinOp_wp iop hsz halw hlsv.1 hrsv.1 hres hlsv.2 hrsv.2 hk
              | _ => exact nomatch heval
          | _ => exact nomatch heval
  | @binRelInt _ rop lhs rhs it hnotCmp _ _ ihl ihr =>
      intro tv heval
      dsimp only [regEvalVal, Bind.bind, Option.bind] at heval
      cases hl : regEvalVal pf.fn locals lhs <;> rw [hl] at heval
      · cases heval
      · rename_i ltv
        cases hr : regEvalVal pf.fn locals rhs <;> rw [hr] at heval
        · cases heval
        · rename_i rtv
          obtain ⟨hlty, ⟨s1, hs1⟩, hwpL⟩ := ihl hl
          obtain ⟨hrty, _, hwpR⟩ := ihr hr
          rcases ltv with ⟨lv, lty⟩; rcases rtv with ⟨rv, rty⟩
          dsimp only at hlty hrty; subst hlty hrty
          cases lv with
          | Int li =>
              cases rv with
              | Int ri =>
                  dsimp only at heval
                  rw [(intType_beq_iff it it).mpr rfl] at heval
                  simp only [↓reduceIte] at heval
                  cases hb : evalPureRelOp rop li ri <;> rw [hb] at heval
                  · cases heval
                  · injection heval with htv; subst htv
                    refine ⟨rfl, ⟨.bool, rfl⟩, fun {s} hsty {k} hk => ?_⟩
                    cases hsty
                    obtain ⟨_, rfl⟩ := sty_ofTy_int_inv hs1
                    obtain ⟨cop, hcop⟩ := relOpToCmpOp?_isSome hnotCmp it.signed
                    dsimp only [compileExprAux]
                    refine hwpL hs1 fun lsv hlsv => hwpR hs1 fun rsv hrsv => ?_
                    exact compileRelBinOp_int_wp hcop hb hlsv hrsv hk
              | _ => exact nomatch heval
          | _ => exact nomatch heval
  | @binRelPtr _ rop lhs rhs hnotCmp _ _ ihl ihr =>
      intro tv heval
      dsimp only [regEvalVal, Bind.bind, Option.bind] at heval
      cases hl : regEvalVal pf.fn locals lhs <;> rw [hl] at heval
      · cases heval
      · rename_i ltv
        cases hr : regEvalVal pf.fn locals rhs <;> rw [hr] at heval
        · cases heval
        · rename_i rtv
          obtain ⟨hlty, _, hwpL⟩ := ihl hl
          obtain ⟨hrty, _, hwpR⟩ := ihr hr
          rcases ltv with ⟨lv, lty⟩; rcases rtv with ⟨rv, rty⟩
          dsimp only at hlty hrty; subst hlty hrty
          cases lv with
          | Ptr lp =>
              cases rv with
              | Ptr rp =>
                  dsimp only at heval
                  cases hpCond :
                    ((PtrType.Raw .None == .Raw .None && PtrType.Raw .None == .Raw .None) &&
                      lp.metadata.isNone && rp.metadata.isNone) <;> rw [hpCond] at heval
                  · cases heval
                  · cases hb : evalPureRelOp rop lp.thin_pointer.addr rp.thin_pointer.addr <;>
                      rw [hb] at heval
                    · cases heval
                    · injection heval with htv; subst htv
                      refine ⟨rfl, ⟨.bool, rfl⟩, fun {s} hsty {k} hk => ?_⟩
                      cases hsty
                      obtain ⟨cop, hcop⟩ := relOpToCmpOp?_isSome hnotCmp .Unsigned
                      dsimp only [compileExprAux]
                      refine hwpL (s := .ptr) rfl fun lsv hlsv =>
                        hwpR (s := .ptr) rfl fun rsv hrsv => ?_
                      exact compileRelBinOp_ptr_wp hcop hb hlsv hrsv hk
              | _ => exact nomatch heval
          | _ => exact nomatch heval

/-! ## 4. Statement, Terminator, Body & Function Refinement (`compileFunc_sound`) -/

private theorem compileStmt_wp {Γ : Env} {rs : List QTy} {Q : Post rs} {X : XPost}
    {pf : ParsedFn} {st st' : RegFrameState} {qEnv : SEnv QVal pf.localSTys} {km : Mem 64}
    (hlocs : ∀ nm ty, pf.fn.locals.get nm = some ty →
      ∃ idx s, findLocalIdx pf.localEntries nm = some (idx, s) ∧ STy.ofTy ty = some s)
    (hsort : LocalKeysSorted st.locals)
    (henv : RegEnvRel pf st.locals qEnv)
    (s : Statement) (hwf : CoreStmtWf pf.fn s = true)
    (hstep : regStepStmt pf.fn st s = some st')
    {k : SEnv QVal pf.localSTys → Expr QVal Cont rs}
    (hk : ∀ qEnv', LocalKeysSorted st'.locals → RegEnvRel pf st'.locals qEnv' → st'.mem = st.mem →
      LeanQbe.T.wp Γ Q X (k qEnv') km) :
    LeanQbe.T.wp Γ Q X (compileStmt pf qEnv s k) km := by
  cases CoreStmtTyped.of_wf hwf with
  | @storageLive nm ty hty =>
      dsimp only [regStepStmt] at hstep; rw [hty] at hstep; cases hstep
      obtain ⟨_, _, hidx, hsty⟩ := hlocs nm ty hty
      exact hk qEnv (localKeysSorted_insertOnly hsort nm (initLocalVal ty))
        (regEnvRel_insert_initLocalVal henv hidx hsty) rfl
  | @storageDead nm _ _ =>
      dsimp only [regStepStmt] at hstep; split at hstep <;> cases hstep
      exact hk qEnv (localKeysSorted_remove hsort nm) (regEnvRel_remove hsort henv nm) rfl
  | @validateLocal nm _ _ hty =>
      dsimp only [regStepStmt] at hstep; rw [hty] at hstep
      cases hloc : st.locals.get nm <;> rw [hloc] at hstep
      · cases hstep
      · rename_i optV; cases optV <;> cases hstep; exact hk qEnv hsort henv rfl
  | @placeMentionLocal _ _ _ =>
      dsimp only [regStepStmt] at hstep; split at hstep <;> cases hstep
      exact hk qEnv hsort henv rfl
  | @deinitLocal nm ty hty =>
      dsimp only [regStepStmt] at hstep; rw [hty] at hstep
      cases hck : st.locals.containsKey nm <;>
        simp only [hck, Bool.false_eq_true, ↓reduceIte] at hstep <;> cases hstep
      obtain ⟨_, _, hidx, hsty⟩ := hlocs nm ty hty
      exact hk qEnv (localKeysSorted_insertOnly hsort nm (initLocalVal ty))
        (regEnvRel_insert_initLocalVal henv hidx hsty) rfl
  | @assignLocal nm rhs dstTy rhsTy hdstTy htRhs htyBeq =>
      dsimp only [regStepStmt] at hstep; rw [hdstTy] at hstep
      simp only [Bind.bind, Option.bind] at hstep
      split at hstep
      · cases hstep
      · cases hrhs : regEvalVal pf.fn st.locals rhs with
        | none => rw [hrhs] at hstep; cases hstep
        | some tv =>
            rw [hrhs] at hstep; dsimp only at hstep
            split at hstep
            · cases hstep
            · cases hstep
              obtain ⟨_, _, hwpRhs⟩ := compileExprAux_val_typed_wp hlocs henv htRhs hrhs
              obtain ⟨idx, sDst, hidx, hsDst⟩ := hlocs nm dstTy hdstTy
              have hsVal : STy.ofTy rhsTy = some sDst :=
                (sty_ofTy_eq_of_beq rhsTy dstTy htyBeq).trans hsDst
              dsimp only [compileStmt]; rw [hidx]; dsimp only [compileValue]
              refine hwpRhs hsVal fun sv hsv => ?_
              exact hk (qEnv.set idx sv)
                (localKeysSorted_insertOnly hsort nm (some tv.val))
                (regEnvRel_assign_local henv hidx hsv) rfl

private theorem regStepStmt_bb_stmtIdx {fn : Function} {st st' : RegFrameState} {s : Statement}
    (h : regStepStmt fn st s = some st') :
    st'.bb = st.bb ∧ st'.stmtIdx = st.stmtIdx + 1 := by
  cases s with
  | StorageLive nm =>
      dsimp only [regStepStmt] at h
      cases h1 : fn.locals.get nm <;> rw [h1] at h <;> cases h
      exact ⟨rfl, rfl⟩
  | StorageDead nm =>
      dsimp only [regStepStmt] at h
      split at h <;> cases h
      exact ⟨rfl, rfl⟩
  | Validate pe _ =>
      cases pe with
      | Local nm =>
          dsimp only [regStepStmt] at h
          cases h0 : fn.locals.get nm <;> rw [h0] at h
          · cases h
          · cases h1 : st.locals.get nm <;> rw [h1] at h
            · cases h
            · rename_i o; cases o <;> cases h; exact ⟨rfl, rfl⟩
      | _ => cases h
  | PlaceMention pe =>
      cases pe with
      | Local nm => dsimp only [regStepStmt] at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
      | _ => cases h
  | SetDiscriminant _ _ => cases h
  | Deinit pe =>
      cases pe with
      | Local nm =>
          dsimp only [regStepStmt] at h
          cases h0 : fn.locals.get nm <;> rw [h0] at h
          · cases h
          · cases hck : st.locals.containsKey nm <;>
              simp only [hck, Bool.false_eq_true, ↓reduceIte] at h <;> cases h
            exact ⟨rfl, rfl⟩
      | _ => cases h
  | Assign dst rhs =>
      cases dst with
      | Local nm =>
          dsimp only [regStepStmt] at h
          cases h1 : fn.locals.get nm <;> rw [h1] at h
          · cases h
          · simp only [Bind.bind, Option.bind] at h
            split at h
            · cases h
            · cases h2 : regEvalVal fn st.locals rhs <;> rw [h2] at h
              · cases h
              · dsimp only at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
      | _ => cases h

private theorem initRegFrame_envRel {pf : ParsedFn}
    (hlocs : ∀ nm ty, pf.fn.locals.get nm = some ty →
      ∃ idx s, findLocalIdx pf.localEntries nm = some (idx, s) ∧ STy.ofTy ty = some s)
    (hargsLen : pf.fn.args.length = pf.argIdxs.length)
    (hargsMatch : ∀ i (h1 : i < pf.fn.args.length) (h2 : i < pf.argIdxs.length),
      findLocalIdx pf.localEntries pf.fn.args[i] = some pf.argIdxs[i])
    {args : List (Value BasicProv)} {qArgs : Tup QVal (flatTysList pf.argSTys)}
    (mm : BasicMem X86_64)
    (hArgsRel : ValsRel pf.argSTys args qArgs) :
    LocalKeysSorted (initRegFrame pf.fn args mm).locals ∧
      RegEnvRel pf (initRegFrame pf.fn args mm).locals
        (initArgEnv (SEnv.default pf.localSTys) pf.argIdxs qArgs) := by
  unfold initRegFrame
  dsimp only
  let retInit := match pf.fn.locals.get pf.fn.ret with
    | some ty => initLocalVal ty
    | none => none
  have hbaseS : LocalKeysSorted
      ((SpecMap.empty (K := LocalName) (V :=
        Option (Value BasicProv))).insertOnly pf.fn.ret retInit) :=
    localKeysSorted_insertOnly localKeysSorted_empty pf.fn.ret retInit
  have hbaseR : RegEnvRel pf
      ((SpecMap.empty (K := LocalName) (V :=
        Option (Value BasicProv))).insertOnly pf.fn.ret retInit)
      (SEnv.default pf.localSTys) := by
    dsimp only [retInit]
    cases hretTy : pf.fn.locals.get pf.fn.ret with
    | none =>
        exact regEnvRel_insert_none (regEnvRel_empty pf (SEnv.default pf.localSTys)) pf.fn.ret
    | some ty =>
        obtain ⟨idxR, sR, hidxR, hsR⟩ := hlocs pf.fn.ret ty hretTy
        exact regEnvRel_insert_initLocalVal
          (regEnvRel_empty pf (SEnv.default pf.localSTys)) hidxR hsR
  have go : ∀ (argNms : List LocalName) (argIdxs : List (Nat × STy))
      (vs : List (Value BasicProv)) (qvs : Tup QVal (flatTysList (argIdxs.map Prod.snd)))
      (locs : SpecMap LocalName (Option (Value BasicProv))) (qEnv : SEnv QVal pf.localSTys),
      argNms.length = argIdxs.length →
      (∀ i (h1 : i < argNms.length) (h2 : i < argIdxs.length),
        findLocalIdx pf.localEntries argNms[i] = some argIdxs[i]) →
      ValsRel (argIdxs.map Prod.snd) vs qvs →
      LocalKeysSorted locs →
      RegEnvRel pf locs qEnv →
      LocalKeysSorted ((argNms.zip vs).foldl (fun m (nm, v) => m.insertOnly nm (some v)) locs) ∧
      RegEnvRel pf ((argNms.zip vs).foldl (fun m (nm, v) => m.insertOnly nm (some v)) locs)
        (initArgEnv qEnv argIdxs qvs) := by
    intro argNms
    induction argNms with
    | nil =>
        intro argIdxs vs qvs locs qEnv hlen _ hvr hs hr
        cases argIdxs with
        | cons _ _ => cases hlen
        | nil =>
            cases vs with
            | cons _ _ => exact hvr.elim
            | nil => cases qvs; exact ⟨hs, hr⟩
    | cons nm restNms ih =>
        intro argIdxs vs qvs locs qEnv hlen hmatch hvr hs hr
        cases argIdxs with
        | nil => cases hlen
        | cons idxPair restIdxs =>
            rcases idxPair with ⟨idx0, s0⟩
            cases vs with
            | nil => exact hvr.elim
            | cons v0 restVs =>
                dsimp only [List.zip_cons_cons, List.foldl_cons, initArgEnv, ValsRel,
                  List.map_cons] at hvr ⊢
                rcases hvr with ⟨hv0, hrest⟩
                have hidx0 : findLocalIdx pf.localEntries nm = some (idx0, s0) :=
                  hmatch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                have hsv0 : ValRel s0 v0 (SVal.ofTup (tupSplit s0.flatTys qvs).1).eval := by
                  cases s0 <;> exact hv0
                exact ih restIdxs restVs (tupSplit s0.flatTys qvs).2
                  (locs.insertOnly nm (some v0))
                  (qEnv.set idx0 (SVal.ofTup (tupSplit s0.flatTys qvs).1))
                  (Nat.succ.inj hlen)
                  (fun i h1 h2 => hmatch (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
                  hrest
                  (localKeysSorted_insertOnly hs nm (some v0))
                  (regEnvRel_assign_local hr hidx0 hsv0)
  exact go pf.fn.args pf.argIdxs args qArgs _ _ hargsLen hargsMatch hArgsRel hbaseS hbaseR

private def BlockInv (Γ : Env) (sigs : FnSigEnv) (pf : ParsedFn)
    (Q : Post pf.retSTy.flatTys) (X : XPost) (km : Mem 64)
    (Js : Tup Cont (repSig (flatTysList pf.localSTys) pf.bbEntries.length)) :
    RegFrameState → Prop := fun st =>
  LocalKeysSorted st.locals →
  ∀ (qEnv : SEnv QVal pf.localSTys),
    RegEnvRel pf st.locals qEnv →
    MemRel st.mem km →
    ∃ idx blk, findBbIdx pf.bbEntries st.bb = some idx ∧
      pf.bbEntries[idx]? = some (st.bb, blk) ∧
      LeanQbe.T.wp Γ Q X
        (compileStmts pf qEnv (blk.statements.drop st.stmtIdx) fun env' =>
          compileTerm sigs pf Js env' blk.terminator) km

private theorem jumpBlock_wp {Γ : Env} {sigs : FnSigEnv} {pf : ParsedFn}
    {Q : Post pf.retSTy.flatTys} {X : XPost} {km : Mem 64}
    {Js : Tup Cont (repSig (flatTysList pf.localSTys) pf.bbEntries.length)}
    (hClosed : Closed Γ Q X (compileBlocks sigs pf Js pf.bbEntries) Js)
    {st : RegFrameState} {target : BbName} {qEnv : SEnv QVal pf.localSTys}
    (hInv : BlockInv Γ sigs pf Q X km Js st)
    (hbb : st.bb = target) (hidx0 : st.stmtIdx = 0)
    (hsort : LocalKeysSorted st.locals)
    (henv : RegEnvRel pf st.locals qEnv)
    (hmem : MemRel st.mem km) :
    ∃ idx lbl, findBbIdx pf.bbEntries target = some idx ∧
      lookupRepLabel Js idx = some lbl ∧ lbl (vals qEnv.toTup) km := by
  obtain ⟨tIdx, tBlk, htIdx, htGet, htWp⟩ :=
    hInv hsort (SEnv.ofTup pf.localSTys (vals qEnv.toTup)) (regEnvRel_ofTup_toTup henv) hmem
  rw [hbb] at htIdx htGet
  rw [hidx0, List.drop_zero] at htWp
  obtain ⟨lbl, hlbl, hlblClose⟩ :=
    closed_lookupRepLabel sigs pf Js pf.bbEntries Js tIdx target tBlk hClosed htGet
  exact ⟨tIdx, lbl, htIdx, hlbl, hlblClose (vals qEnv.toTup) km htWp⟩

private theorem compileTerm_wp {Γ : Env} {sigs : FnSigEnv} {pf : ParsedFn}
    {Qmr : Value BasicProv → BasicMem X86_64 → Prop} {Amr : BasicMem X86_64 → Prop}
    {Q : Post pf.retSTy.flatTys} {X : XPost} {km : Mem 64}
    {Js : Tup Cont (repSig (flatTysList pf.localSTys) pf.bbEntries.length)}
    (hlocs : ∀ nm ty, pf.fn.locals.get nm = some ty →
      ∃ idx s, findLocalIdx pf.localEntries nm = some (idx, s) ∧ STy.ofTy ty = some s)
    (hretIdx : findLocalIdx pf.localEntries pf.fn.ret = some (pf.retIdx, pf.retSTy))
    (hClosed : Closed Γ Q X (compileBlocks sigs pf Js pf.bbEntries) Js)
    (hQ : ∀ mv mm' qr, ValRel pf.retSTy mv qr → MemRel mm' km → Qmr mv mm' → Q qr km)
    (hA : ∀ mm', MemRel mm' km → Amr mm' → X mrSpecAbortSym [] () km)
    {st : RegFrameState} {qEnv : SEnv QVal pf.localSTys}
    (hsort : LocalKeysSorted st.locals)
    (henv : RegEnvRel pf st.locals qEnv)
    (hmem : MemRel st.mem km)
    (term : Terminator)
    (hwfTerm : CoreTermWf pf.fn term = true)
    (hstep : match regStepTerm pf.fn st term with
      | .next st' => BlockInv Γ sigs pf Q X km Js st'
      | .call callee args dest nb locals mem =>
          ∃ P E, FnSpecEnv.empty X86_64 callee args mem P E ∧
            (∀ rv mem', P rv mem' →
              BlockInv Γ sigs pf Q X km Js ⟨nb, 0, locals.insertOnly dest (some rv), mem'⟩) ∧
            (∀ mem', E mem' → Amr mem')
      | .returned v mem => Qmr v mem
      | .abort mem => Amr mem
      | .ub => False) :
    LeanQbe.T.wp Γ Q X (compileTerm sigs pf Js qEnv term) km := by
  cases CoreTermTyped.of_wf hwfTerm with
  | @goto target _ =>
      dsimp only [regStepTerm] at hstep
      cases hgt : (pf.fn.blocks.get target).isSome <;>
        simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨tIdx, lbl, htIdx, hlbl, hlblWp⟩ :=
        jumpBlock_wp hClosed hstep rfl rfl hsort henv hmem
      dsimp only [compileTerm, jumpRepLabel]
      rw [htIdx]; dsimp only; rw [hlbl]; exact hlblWp
  | unreachable => exact hstep.elim
  | @abort retLoc _ _ _ =>
      dsimp only [regStepTerm] at hstep
      cases hab : ((pf.fn.locals.get retLoc).isSome && st.locals.containsKey retLoc) <;>
        simp only [hab, Bool.false_eq_true, ↓reduceIte] at hstep
      dsimp only [compileTerm]
      exact hA st.mem hmem hstep
  | @assume cond retLoc nb hgetRetLoc _ htCond =>
      obtain ⟨_, _, hidxRet, hsRet⟩ := hlocs retLoc MiniRust.unitTy hgetRetLoc
      have hinitRet : initLocalVal MiniRust.unitTy = some MiniRust.unitValue := by
        unfold initLocalVal; simp only [ty_beq_unit, ↓reduceIte]
      dsimp only [regStepTerm] at hstep
      cases hasm : (pf.fn.locals.get retLoc == some MiniRust.unitTy &&
          st.locals.containsKey retLoc && (pf.fn.blocks.get nb).isSome)
      · rw [hasm] at hstep; exact hstep.elim
      · rw [hasm] at hstep
        cases hcond : regEvalVal pf.fn st.locals cond with
        | none => rw [hcond] at hstep; exact hstep.elim
        | some tv =>
            rw [hcond] at hstep
            obtain ⟨hcty, _, hwpCond⟩ := compileExprAux_val_typed_wp hlocs henv htCond hcond
            rcases tv with ⟨cv, cty⟩; dsimp only at hcty; subst hcty
            cases cv with
            | Bool b =>
                cases b with
                | false => exact False.elim hstep
                | true =>
                    dsimp only at hstep
                    dsimp only [compileTerm, compileValue, jumpRepLabel]
                    refine hwpCond (s := .bool) rfl fun sv hsv => ?_
                    cases sv with
                    | bool _ =>
                        have hsort' := localKeysSorted_insertOnly hsort
                          retLoc (some MiniRust.unitValue)
                        have henv' : RegEnvRel pf
                            (st.locals.insertOnly retLoc (some MiniRust.unitValue)) qEnv := by
                          rw [← hinitRet]
                          exact regEnvRel_insert_initLocalVal henv hidxRet hsRet
                        obtain ⟨tIdx, lbl, htIdx, hlbl, hlblWp⟩ :=
                          jumpBlock_wp hClosed hstep rfl rfl hsort' henv' hmem
                        rw [htIdx]; dsimp only; rw [hlbl]
                        exact ⟨fun _ => hlblWp, fun hf => by rw [hsv] at hf; cases hf⟩
            | _ => exact False.elim hstep
  | @switchInt val cases fallback it htVal _ hcasesAll =>
      dsimp only [regStepTerm] at hstep
      cases hval : regEvalVal pf.fn st.locals val with
      | none => rw [hval] at hstep; exact hstep.elim
      | some tv =>
          rw [hval] at hstep
          obtain ⟨hdty, ⟨sD, hsD⟩, hwpVal⟩ := compileExprAux_val_typed_wp hlocs henv htVal hval
          rcases tv with ⟨dv, dty⟩; dsimp only at hdty; subst hdty
          cases dv with
          | Int i =>
              dsimp only at hstep
              cases hsw : (pf.fn.blocks.get ((cases.get i).getD fallback)).isSome <;>
                simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hstep
              obtain ⟨hsz, rfl⟩ := sty_ofTy_int_inv hsD
              dsimp only [compileTerm, compileValue]
              refine hwpVal hsD fun sv hsv => ?_
              cases sv with
              | int _ qdv =>
                  rcases hsv with ⟨hirep, hqdv⟩
                  have hcasesRep : ∀ k' tgt', (k', tgt') ∈ cases.entries →
                      it.canRepresent k' = true :=
                    fun k' tgt' hmemC => (hcasesAll (k', tgt') hmemC).1
                  refine compileSwitchCases_wp pf Js qEnv km hsz
                    hirep hqdv fallback cases.entries hcasesRep ?_
                  have htargetEq : (cases.get i).getD fallback =
                      match cases.entries.find? (fun (ek, _) => compare ek i == .eq) with
                      | some (_, bb) => bb
                      | none => fallback := by
                    unfold SpecMap.get; cases cases.entries.find? _ <;> rfl
                  exact jumpBlock_wp hClosed hstep htargetEq rfl hsort henv hmem
          | _ => exact hstep.elim
  | return_ =>
      dsimp only [regStepTerm] at hstep
      cases hretTy : pf.fn.locals.get pf.fn.ret with
      | none => rw [hretTy] at hstep; exact hstep.elim
      | some _ =>
          rw [hretTy] at hstep
          cases hret : st.locals.get pf.fn.ret with
          | none => rw [hret] at hstep; exact hstep.elim
          | some optV =>
              rw [hret] at hstep
              cases optV with
              | none => exact hstep.elim
              | some rv =>
                  obtain ⟨sv, hget, hval⟩ :=
                    henv pf.fn.ret pf.retIdx pf.retSTy hretIdx rv hret
                  dsimp only [compileTerm]
                  rw [hget]; simp only [↓reduceDIte]
                  exact hQ rv st.mem sv.eval hval hmem hstep

public section

/-- End-to-end refinement of `compileParsedBody`: any `RegSafeExec` proof on `pf.fn`
(with `CoreFnOk pf`) transfers directly to `LeanQbe.T.Func.wp Γ (compileParsedBody sigs pf)`. -/
theorem compileParsedBody_sound {Γ : Env} {sigs : FnSigEnv} {pf : ParsedFn}
    (hok : CoreFnOk pf)
    (hargsLen : pf.fn.args.length = pf.argIdxs.length)
    (hargsMatch : ∀ i (h1 : i < pf.fn.args.length) (h2 : i < pf.argIdxs.length),
      findLocalIdx pf.localEntries pf.fn.args[i] = some pf.argIdxs[i])
    (hretIdx : findLocalIdx pf.localEntries pf.fn.ret = some (pf.retIdx, pf.retSTy))
    (hstart : findBbIdx pf.bbEntries pf.fn.start = some pf.startBbIdx)
    {args : List (Value BasicProv)} {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {mm : BasicMem X86_64} {km : Mem 64}
    {Qmr : Value BasicProv → BasicMem X86_64 → Prop} {Amr : BasicMem X86_64 → Prop}
    {Q : Post pf.retSTy.flatTys} {X : XPost}
    (hArgsRel : ValsRel pf.argSTys args qArgs)
    (hMem : MemRel mm km)
    (hWp : RegFuncWp (FnSpecEnv.empty X86_64) pf.fn args mm Qmr Amr)
    (hQ : ∀ mv mm' qr, ValRel pf.retSTy mv qr → MemRel mm' km → Qmr mv mm' → Q qr km)
    (hA : ∀ mm', MemRel mm' km → Amr mm' → X mrSpecAbortSym [] () km) :
    LeanQbe.T.Func.wp Γ (compileParsedBody sigs pf) qArgs km Q X := by
  obtain ⟨hlocs, hbbs, hwfAll⟩ := hok
  dsimp only [LeanQbe.T.Func.wp, compileParsedBody, jumpRepLabel]
  intro Js hClosed
  dsimp only at hClosed ⊢
  have hInitEnv := initRegFrame_envRel hlocs hargsLen hargsMatch mm hArgsRel
  have hInv : BlockInv Γ sigs pf Q X km Js (initRegFrame pf.fn args mm) := by
    apply hWp (BlockInv Γ sigs pf Q X km Js)
    intro st hstep hsort qEnv henv hmem
    unfold regStep at hstep
    cases hblk : pf.fn.blocks.get st.bb with
    | none => rw [hblk] at hstep; exact hstep.elim
    | some blk =>
        rw [hblk] at hstep; dsimp only at hstep
        obtain ⟨idx, hidx, hgetBlk⟩ := hbbs st.bb blk hblk
        have hmemBb : (st.bb, blk) ∈ pf.bbEntries := List.mem_of_getElem? hgetBlk
        obtain ⟨hwfStmts, hwfTerm⟩ := hwfAll (st.bb, blk) hmemBb
        refine ⟨idx, blk, hidx, hgetBlk, ?_⟩
        cases hstmt : blk.statements[st.stmtIdx]? with
        | some s =>
            rw [hstmt] at hstep; dsimp only at hstep
            cases hst' : regStepStmt pf.fn st s with
            | none => rw [hst'] at hstep; exact hstep.elim
            | some st' =>
                rw [hst'] at hstep; dsimp only at hstep
                have hsMem : s ∈ blk.statements := List.mem_of_getElem? hstmt
                obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hstmt
                have hdrop : blk.statements.drop st.stmtIdx =
                    s :: blk.statements.drop (st.stmtIdx + 1) := by
                  rw [← heq]
                  exact List.drop_eq_getElem_cons hlt
                rw [hdrop]
                dsimp only [compileStmts]
                refine compileStmt_wp hlocs hsort henv s (hwfStmts s hsMem) hst' ?_
                intro qEnv' hsort' henv' hmemEq
                have hbbEq : st'.bb = st.bb ∧ st'.stmtIdx = st.stmtIdx + 1 :=
                  regStepStmt_bb_stmtIdx hst'
                obtain ⟨idx', blk', hidx', hgetBlk', hcont⟩ :=
                  hstep hsort' qEnv' henv' (hmemEq ▸ hmem)
                rw [hbbEq.1] at hidx' hgetBlk'
                rw [hidx] at hidx'; cases hidx'
                rw [hgetBlk] at hgetBlk'; cases hgetBlk'
                rw [hbbEq.2] at hcont
                exact hcont
        | none =>
            rw [hstmt] at hstep; dsimp only at hstep
            have hdropNil : blk.statements.drop st.stmtIdx = [] :=
              List.drop_eq_nil_of_le (Nat.le_of_not_lt fun hlt => by
                have := List.getElem?_eq_getElem hlt; rw [this] at hstmt; cases hstmt)
            rw [hdropNil]
            dsimp only [compileStmts]
            exact compileTerm_wp hlocs hretIdx hClosed hQ hA hsort henv hmem
              blk.terminator hwfTerm hstep
  obtain ⟨sIdx, lbl, hsIdx, hlbl, hlblWp⟩ :=
    jumpBlock_wp hClosed hInv rfl rfl hInitEnv.1 hInitEnv.2 hMem
  have hstartIdx : pf.startBbIdx = sIdx := Option.some.inj (hstart.symm.trans hsIdx)
  rw [hstartIdx, hlbl]
  exact hlblWp

/-- Function-level compiler soundness theorem taking `parseFn sym fn = some pf`
(deriving `compileFunc [] sym fn = some (compileParsedFn [] pf)` and `args`/`ret`/`start`
via `parseFn_props`). -/
theorem compileFunc_sound {Γ : Env} {sym : Sym} {fn : Function} {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf)
    (hok : CoreFnOk pf)
    {args : List (Value BasicProv)} {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {mm : BasicMem X86_64} {km : Mem 64}
    {Qmr : Value BasicProv → BasicMem X86_64 → Prop} {Amr : BasicMem X86_64 → Prop}
    {Q : Post pf.retSTy.flatTys} {X : XPost}
    (hArgsRel : ValsRel pf.argSTys args qArgs)
    (hMem : MemRel mm km)
    (hWp : RegFuncWp (FnSpecEnv.empty X86_64) pf.fn args mm Qmr Amr)
    (hQ : ∀ mv mm' qr, ValRel pf.retSTy mv qr → MemRel mm' km → Qmr mv mm' → Q qr km)
    (hA : ∀ mm', MemRel mm' km → Amr mm' → X mrSpecAbortSym [] () km) :
    compileFunc [] sym fn = some (compileParsedFn [] pf) ∧
      LeanQbe.T.Func.wp Γ (compileParsedFn [] pf).body qArgs km Q X := by
  have hcomp : compileFunc [] sym fn = some (compileParsedFn [] pf) := by
    unfold compileFunc; rw [hparse]; rfl
  obtain ⟨_, hargsLen, hargsMatch, hretIdx, hstart⟩ := parseFn_props hparse
  exact ⟨hcomp,
    compileParsedBody_sound hok hargsLen hargsMatch hretIdx hstart hArgsRel hMem hWp hQ hA⟩

end

end LeanQbe.T.Frontend.MiniRustSpec
