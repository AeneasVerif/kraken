/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Sim.LimbSpec
public import LeanQbe.T.Examples.Quartz.Sim.LowerTFlat
public import LeanQbe.T.LeanLCNF.LExprSem
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax
meta import LeanQbe.T.Logic.FrameCalc.HypFrameSyntax

/-!
# Single-Step Compiler Soundness (`Quartz.Sim.StepSound`)

Universal `<= std3` weakest-precondition refinement theorems (`set_option framecalc.check true`,
`0` `sorry`, `0` `OpCode.wp` / `Operation.interp` in `simp`) connecting `LowerTFlat` directly to
`WordModule` and multi-clock / async-reset / ICG `SimModule` reference semantics via
`LExpr.wp` and `lExprToTFlat_func_sound`:
- **`simStep_wp_refines_wordModule`**: `compileWordStep` refines `WordModule.step`.
- **`evalComb_wp_refines_simModule`**: `compileSimEvalComb` refines clockless `SimModule.evalComb`
  (leaving register state untouched, certifying T2 clockless paths such as `safe_kill`/`uio_oe`).
- **`applyAsyncResets_wp_refines_simModule`**: `compileSimApplyAsyncResets` refines clockless
  `SimModule.applyAsyncResets` (supporting arbitrary non-zero `resetVal` seeds).
- **`tickMask_wp_refines_simModule`**: `compileSimTickMask` refines coincident multi-domain NBA
  `SimModule.stepMask` (certifying async-reset precedence + split-bank ICG stutter).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Quartz.Sim

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz.Backend

/-! ## 1. Separation-Logic Function Specifications (`@[expose] public section`) -/

@[expose] public section

/-- Specification for `compileWordStep` (`fn(pIn, pSt, pOut, pTmp) -> 1#64`). -/
def wordStepSpec {In Reg Out : List Nat} (wm : WordModule In Reg Out) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (pIn, pSt, pOut, pTmp, ()) m Q _ =>
    ∃ (ins : BitVecs In) (regs : BitVecs Reg)
      (out0 tmpWords : List (BitVec 64)) (R : Mem 64 → Prop),
      out0.length = Out.length ∧
      SimArenaMem pIn pSt pOut pTmp (encodeHVec64 ins) (encodeHVec64 regs) out0 tmpWords R m ∧
      ∀ m' : Mem 64,
        SimArenaMem pIn pSt pOut pTmp (encodeHVec64 ins)
          (encodeHVec64 (wm.step ins regs).1) (encodeHVec64 (wm.step ins regs).2)
          tmpWords R m' →
        Q (1#64, ()) m'

/-- Specification for clockless `compileSimEvalComb` (`fn(pIn, pSt, pOut) -> 1#64`). -/
def simEvalCombSpec {In Reg Out : List Nat} (sm : SimModule In Reg Out) :
    Spec [i64, i64, i64] [i64] :=
  fun (pIn, pSt, pOut, ()) m Q _ =>
    ∃ (ins : BitVecs In) (regs : BitVecs Reg)
      (out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      out0.length = Out.length ∧
      (array64 pIn (encodeHVec64 ins) ⋆ array64 pSt (encodeHVec64 regs) ⋆
        array64 pOut out0 ⋆ R) m ∧
      ∀ m' : Mem 64,
        (array64 pIn (encodeHVec64 ins) ⋆ array64 pSt (encodeHVec64 regs) ⋆
          array64 pOut (encodeHVec64 (sm.evalComb ins regs)) ⋆ R) m' →
        Q (1#64, ()) m'

/-- Specification for clockless `compileSimApplyAsyncResets` (`fn(pIn, pSt) -> 1#64`). -/
def simApplyAsyncResetsSpec {In Reg Out : List Nat} (sm : SimModule In Reg Out) :
    Spec [i64, i64] [i64] :=
  fun (pIn, pSt, ()) m Q _ =>
    ∃ (ins : BitVecs In) (regs : BitVecs Reg) (R : Mem 64 → Prop),
      (array64 pIn (encodeHVec64 ins) ⋆ array64 pSt (encodeHVec64 regs) ⋆ R) m ∧
      ∀ m' : Mem 64,
        (array64 pIn (encodeHVec64 ins) ⋆
          array64 pSt (encodeHVec64 (sm.applyAsyncResets ins regs)) ⋆ R) m' →
        Q (1#64, ()) m'

/-- Specification for coincident multi-domain NBA `compileSimTickMask`
(`fn(pIn, pSt, pOut, domMask) -> 1#64`). -/
def simTickMaskSpec {In Reg Out : List Nat} (sm : SimModule In Reg Out) :
    Spec [i64, i64, i64, i64] [i64] :=
  fun (pIn, pSt, pOut, domMaskV, ()) m Q _ =>
    ∃ (ins : BitVecs In) (regs : BitVecs Reg)
      (out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      out0.length = Out.length ∧
      (array64 pIn (encodeHVec64 ins) ⋆ array64 pSt (encodeHVec64 regs) ⋆
        array64 pOut out0 ⋆ R) m ∧
      ∀ m' : Mem 64,
        let stepRes := sm.stepMask domMaskV.toNat ins regs
        (array64 pIn (encodeHVec64 ins) ⋆ array64 pSt (encodeHVec64 stepRes.1) ⋆
          array64 pOut (encodeHVec64 stepRes.2) ⋆ R) m' →
        Q (1#64, ()) m'

end

/-! ## 2. Named-Environment (`VEnv`), Load/Store, & Operator `LExpr.wp` Helpers -/

public section

private theorem venv_set_ne (ρ : VEnv) {id i : Nat} (hne : i ≠ id) (t : Ty) (v : Val t) :
    (ρ.set id t v) i = ρ i := by
  simp [VEnv.set, hne]

private theorem venv_set_ne' (ρ : VEnv) {id i : Nat} (hne : i ≠ id) {t : Ty} {v : Val t} :
    (ρ.set id t v) i = ρ i :=
  venv_set_ne ρ hne t v

private theorem venv_get_set_i64 (ρ : VEnv) (id : Nat) (v : BitVec 64) :
    (ρ.set id i64 v).get id i64 = some v := by
  dsimp only [VEnv.get, VEnv.set, castTy]
  simp

private theorem venv_get_set_bool (ρ : VEnv) (id : Nat) (b : Bool) :
    (ρ.set id .bool b).get id .bool = some b := by
  dsimp only [VEnv.get, VEnv.set, castTy]
  simp

private theorem venv_get_set_ne (ρ : VEnv) {id1 id2 : Nat} (hne : id2 ≠ id1)
    (t1 t2 : Ty) (v : Val t1) :
    (ρ.set id1 t1 v).get id2 t2 = ρ.get id2 t2 := by
  dsimp only [VEnv.get]
  rw [venv_set_ne ρ hne]

private theorem venv_get_eq_of_eq {ρ1 ρ2 : VEnv} {id : Nat} {t : Ty} (h : ρ1 id = ρ2 id) :
    ρ1.get id t = ρ2.get id t := by
  dsimp only [VEnv.get]
  rw [h]

private theorem larg_eval_var_i64 {ρ : VEnv} {id : Nat} {v : BitVec 64}
    (h : ρ.get id i64 = some v) :
    LArg.eval ρ i64 (.var id i64) = some v := by
  dsimp only [LArg.eval]
  simpa using h

private theorem larg_eval_var_bool {ρ : VEnv} {id : Nat} {b : Bool}
    (h : ρ.get id .bool = some b) :
    LArg.eval ρ .bool (.var id .bool) = some b := by
  dsimp only [LArg.eval]
  simpa using h

private theorem eval_tmp_i64 {ρ : VEnv} {id : Nat} {v : BitVec 64}
    (h : ρ.get id i64 = some v) :
    LArg.eval ρ i64 (tmpLArg id i64) = some v :=
  larg_eval_var_i64 h

private theorem eval_tmp_bool {ρ : VEnv} {id : Nat} {b : Bool}
    (h : ρ.get id .bool = some b) :
    LArg.eval ρ .bool (tmpLArg id .bool) = some b :=
  larg_eval_var_bool h

private theorem eval_tmp_set_i64 (ρ : VEnv) (id : Nat) (v : BitVec 64) :
    LArg.eval (ρ.set id i64 v) i64 (tmpLArg id i64) = some v :=
  eval_tmp_i64 (venv_get_set_i64 ρ id v)

private theorem eval_tmp_set_bool (ρ : VEnv) (id : Nat) (b : Bool) :
    LArg.eval (ρ.set id .bool b) .bool (tmpLArg id .bool) = some b :=
  eval_tmp_bool (venv_get_set_bool ρ id b)

private theorem eval_slot_set_ne {ρ : VEnv} {s tid : Nat} {t : Ty} {vt : Val t} {v : BitVec 64}
    (h : LArg.eval ρ i64 (slotLArg s) = some v) (hne : 16 + s ≠ tid) :
    LArg.eval (ρ.set tid t vt) i64 (slotLArg s) = some v := by
  dsimp only [slotLArg, LArg.eval] at h ⊢
  rwa [venv_get_set_ne _ hne]

private theorem larg_eval_imm_i64 (ρ : VEnv) (v : BitVec 64) :
    LArg.eval ρ i64 (imm64Arg v) = some v := rfl

private theorem mkLet1_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {sig : List Ty} {rt : Ty} (code : OpCode sig [rt]) (args : List LArg)
    (dst : LVar) (k : LExpr) (ρ : VEnv) (J : JEnv) (m : Mem 64)
    (xs : Tup Val sig) (res : Val rt)
    (hdst : dst.ty = rt)
    (hargs : evalArgs ρ sig args = some xs)
    (hop : code.wp xs (fun r => r = (res, ())))
    (hk : LExpr.wp Γ Q X k (ρ.set dst.id rt res) J m) :
    LExpr.wp Γ Q X (mkLet1 code args dst k) ρ J m := by
  refine ⟨by simp [hdst], xs, hargs, ?_⟩
  exact OpCode.wp_mono code xs (fun r hr => by subst hr; exact hk) hop

private theorem mkCmp64_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (o : CmpOp) (a b : LArg) (dst : LVar) (k : LExpr) (ρ : VEnv) (J : JEnv) (m : Mem 64)
    (xa xb : BitVec 64) (res : Bool)
    (hdst : dst.ty = .bool)
    (hargs : evalArgs ρ [i64, i64] [a, b] = some (xa, xb, ()))
    (hop : o.evalBits xa xb = res)
    (hk : LExpr.wp Γ Q X k (ρ.set dst.id .bool res) J m) :
    LExpr.wp Γ Q X (mkLet1 (.cmp o i64) [a, b] dst k) ρ J m :=
  mkLet1_wp (.cmp o i64 .bool rfl) [a, b] dst k ρ J m (xa, xb, ()) res hdst hargs
    (by dsimp only [OpCode.wp, liftCmp]; rw [hop]) hk

private theorem ne_of_lt_add {i a k : Nat} (h : i < a) : i ≠ a + k :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right a k))

private theorem lt_add_of_lt {i a k : Nat} (h : i < a) : i < a + k :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right a k)

private theorem le16_tmpBase (n : Nat) : 16 ≤ tmpBaseOf n :=
  Nat.le_trans (Nat.le_add_right 16 _) (Nat.le_add_right _ 16)

private theorem add16_le_tmpBase {k n : Nat} (h : k ≤ n) : 16 + k ≤ tmpBaseOf n := by
  dsimp only [tmpBaseOf]
  exact Nat.le_trans
    (Nat.add_le_add_left (Nat.le_trans h (Nat.le_mul_of_pos_left n (by decide))) 16)
    (Nat.le_add_right _ 16)

private theorem add16_lt_tmpBase {k n : Nat} (h : k ≤ n) : 16 + k < tmpBaseOf n := by
  dsimp only [tmpBaseOf]
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.le_trans h (Nat.le_mul_of_pos_left n (by decide))) 16)
    (Nat.lt_add_of_pos_right (by decide))

private theorem lt_tmpBase_of_lt16 {i n : Nat} (h : i < 16) : i < tmpBaseOf n :=
  Nat.lt_of_lt_of_le h (le16_tmpBase n)

private theorem add16_2mul_le_tmpBase (n : Nat) : 16 + 2 * n ≤ tmpBaseOf n :=
  Nat.le_add_right _ 16

private theorem ne_of_lt16_add16 {p s : Nat} (hp : p < 16) : p ≠ 16 + s :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le hp (Nat.le_add_right 16 s))

private theorem add_succ_right_eq (a b : Nat) : a + (b + 1) = a + 1 + b := by
  rw [Nat.add_assoc, Nat.add_comm b 1, ← Nat.add_assoc]

private theorem bv64_add_8mul_succ (p : BitVec 64) (idx : Nat) :
    p + BitVec.ofNat 64 (8 * idx) + 8 = p + BitVec.ofNat 64 (8 * (idx + 1)) := by
  change p + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 8 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

/-- Inductive `LExpr.wp` rule for `emitLoadSlots` over `array64 basePtr words`. -/
private theorem emitLoadSlots_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptrId : Nat} {basePtr : BitVec 64} {words : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (slot0 : Nat) (hm : (array64 basePtr words ⋆ R) m) (hptrLt : ptrId < 16) :
    ∀ (idx count tmpId : Nat) (ρ : VEnv) (J : JEnv) (k : LExpr)
      (_hsum : idx + count = words.length),
      16 + slot0 + words.length ≤ tmpId →
      ρ.get ptrId i64 = some basePtr →
      (∀ ρ' : VEnv,
        (∀ i < tmpId, (i < 16 + slot0 + idx ∨ 16 + slot0 + words.length ≤ i) → ρ' i = ρ i) →
        (∀ j (hj : j < count),
          ρ'.get (16 + (slot0 + idx + j)) i64 =
            some (words[idx + j]'(by rw [← _hsum]; exact Nat.add_lt_add_left hj idx))) →
        LExpr.wp Γ Q X k ρ' J m) →
      LExpr.wp Γ Q X (emitLoadSlots (.var ptrId i64) slot0 idx count tmpId k) ρ J m
  | idx, 0, _, ρ, J, k, _, _, _, hk =>
    hk ρ (fun _ _ _ => rfl) (fun _ hj => nomatch hj)
  | idx, rem + 1, tmpId, ρ, J, k, hsum, htmp, hptr, hk => by
    have hidxLt : idx < words.length :=
      hsum ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self idx)
        (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rem)) idx)
    have hld := loadVal_array64 (i := idx) hidxLt hm
    let wv := words[idx]'hidxLt
    let dstId := 16 + (slot0 + idx)
    have hdstEq : dstId = 16 + slot0 + idx := (Nat.add_assoc 16 slot0 idx).symm
    have hdstLtTmp : dstId < tmpId :=
      Nat.lt_of_lt_of_le (hdstEq ▸ Nat.add_lt_add_left hidxLt (16 + slot0)) htmp
    have hstep : ∀ ρ0 : VEnv,
        (∀ i < tmpId, ρ0 i = ρ i) →
        ρ0.get ptrId i64 = some basePtr →
        LExpr.wp Γ Q X (emitLoadSlots (.var ptrId i64) slot0 (idx + 1) rem tmpId k)
          (ρ0.set dstId i64 wv) J m := by
      intro ρ0 hpres0 hptr0
      refine emitLoadSlots_wp slot0 hm hptrLt (idx + 1) rem tmpId (ρ0.set dstId i64 wv) J k
        (by rw [← add_succ_right_eq, hsum]) htmp ?_ (fun ρ' hpres' hgot' => ?_)
      · rw [venv_get_set_ne _ (ne_of_lt16_add16 hptrLt), hptr0]
      · refine hk ρ' (fun i hiLt hbd => ?_) (fun j hj => ?_)
        · have hb' : i < 16 + slot0 + (idx + 1) ∨ 16 + slot0 + words.length ≤ i :=
            hbd.imp (fun h => Nat.lt_succ_of_lt h) id
          rw [hpres' i hiLt hb']
          have hneDst : i ≠ dstId := by
            rw [hdstEq]
            rcases hbd with hlt | hge
            · exact Nat.ne_of_lt hlt
            · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidxLt (16 + slot0)) hge)
          exact (venv_set_ne ρ0 hneDst i64 wv).trans (hpres0 i hiLt)
        · cases j with
          | zero =>
            have hpresDst : ρ'.get dstId i64 = (ρ0.set dstId i64 wv).get dstId i64 :=
              venv_get_eq_of_eq (hpres' dstId hdstLtTmp (Or.inl (hdstEq ▸ Nat.lt_succ_self _)))
            rw [Nat.add_zero, hpresDst, venv_get_set_i64]
            simp [wv]
          | succ j' =>
            have hg := hgot' j' (Nat.lt_of_succ_lt_succ hj)
            have h1 : slot0 + idx + (j' + 1) = slot0 + (idx + 1) + j' := by
              rw [add_succ_right_eq (slot0 + idx) j', Nat.add_assoc slot0 idx 1]
            have h2 : idx + (j' + 1) = idx + 1 + j' := add_succ_right_eq idx j'
            simpa [h1, h2] using hg
    unfold emitLoadSlots
    by_cases hidx0 : idx = 0
    · subst hidx0
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [show basePtr + BitVec.ofNat 64 (8 * 0) = basePtr by simp] at hld
      exact ⟨rfl, basePtr, larg_eval_var_i64 hptr, wv, hld, hstep ρ (fun _ _ => rfl) hptr⟩
    · have hbeq : (idx == 0) = false := beq_false_of_ne hidx0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      let addr := basePtr + BitVec.ofNat 64 (8 * idx)
      refine mkLet1_wp (.add i64) [.var ptrId i64, imm64Arg (BitVec.ofNat 64 (8 * idx))]
        (tmpLVar tmpId i64) _ ρ J m (basePtr, BitVec.ofNat 64 (8 * idx), ()) addr rfl ?_ rfl ?_
      · dsimp only [evalArgs]
        rw [larg_eval_var_i64 hptr, larg_eval_imm_i64]
      · have hptrLtTmp : ptrId < tmpId :=
          Nat.lt_of_lt_of_le hptrLt
            (Nat.le_trans (Nat.le_trans (Nat.le_add_right 16 slot0) (Nat.le_add_right _ _)) htmp)
        refine ⟨rfl, addr, eval_tmp_set_i64 ρ tmpId addr, wv, hld, ?_⟩
        exact hstep (ρ.set tmpId i64 addr)
          (fun i hi => venv_set_ne ρ (Nat.ne_of_lt hi) i64 addr)
          (by rw [venv_get_set_ne _ (Nat.ne_of_lt hptrLtTmp), hptr])

/-- Pointwise evaluation predicate for `emitStoreArgs` operands below `tmpId`. -/
private def ArgsEval64 (ρ : VEnv) (tmpId : Nat) : List LArg → List (BitVec 64) → Prop
  | [], [] => True
  | a :: as, v :: vs =>
    LArg.eval ρ i64 a = some v ∧
    (∀ id ty, a = .var id ty → id < tmpId) ∧
    ArgsEval64 ρ tmpId as vs
  | _, _ => False

private theorem argsEval64_congr {ρ1 ρ2 : VEnv} {tmpId : Nat}
    (hpres : ∀ i < tmpId, ρ1 i = ρ2 i) :
    ∀ {args : List LArg} {vals : List (BitVec 64)},
      ArgsEval64 ρ2 tmpId args vals → ArgsEval64 ρ1 tmpId args vals
  | [], [], _ => trivial
  | a :: as, v :: vs, ⟨ha, hbd, hrest⟩ => by
    refine ⟨?_, hbd, argsEval64_congr hpres hrest⟩
    cases a with
    | imm _ _ => exact ha
    | var id ty =>
      have hlt := hbd id ty rfl
      dsimp only [LArg.eval] at ha ⊢
      rw [venv_get_eq_of_eq (hpres id hlt)]
      exact ha

/-- Inductive `LExpr.wp` rule for `emitStoreArgs` over `array64 (basePtr + 8 * idx) old`. -/
private theorem emitStoreArgsAux_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptrId : Nat} {basePtr : BitVec 64} (hptrLt : ptrId < 16) :
    ∀ (idx : Nat) (args : List LArg) (vals old : List (BitVec 64)) (tmpId : Nat)
      (ρ : VEnv) (J : JEnv) (R : Mem 64 → Prop) (m : Mem 64) (k : LExpr),
      16 ≤ tmpId →
      ρ.get ptrId i64 = some basePtr →
      ArgsEval64 ρ tmpId args vals →
      old.length = vals.length →
      (array64 (basePtr + BitVec.ofNat 64 (8 * idx)) old ⋆ R) m →
      (∀ ρ' m',
        (∀ i < tmpId, ρ' i = ρ i) →
        (array64 (basePtr + BitVec.ofNat 64 (8 * idx)) vals ⋆ R) m' →
        LExpr.wp Γ Q X k ρ' J m') →
      LExpr.wp Γ Q X (emitStoreArgs (.var ptrId i64) idx args tmpId k) ρ J m
  | _, [], [], [], _, ρ, J, _, m, k, _, _, _, _, hm, hk =>
    hk ρ m (fun _ _ => rfl) hm
  | _, [], _ :: _, _, _, _, _, _, _, _, _, _, harg, _, _, _ => False.elim harg
  | _, _ :: _, [], _, _, _, _, _, _, _, _, _, harg, _, _, _ => False.elim harg
  | _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, hlen, _, _ => by simp at hlen
  | idx, a :: arest, v :: vrest, o :: orest, tmpId, ρ, J, R, m, k,
      htmp, hptr, ⟨ha, hbd, hrest⟩, hlen, hm, hk => by
    have hlen' : orest.length = vrest.length := Nat.succ.inj hlen
    let curAddr := basePtr + BitVec.ofNat 64 (8 * idx)
    let nxtAddr := basePtr + BitVec.ofNat 64 (8 * (idx + 1))
    have hmCell : (cell64 curAddr o ⋆ (array64 nxtAddr orest ⋆ R)) m := by
      dsimp only [curAddr, nxtAddr]
      rw [← bv64_add_8mul_succ]
      rw [array64_cons, sep_assoc] at hm
      exact hm
    obtain ⟨hstOk, hm1⟩ := store_cell64 v hmCell
    generalize hm1Eq : storeMem m i64 curAddr v = m1 at hm1
    have hm1Next : (array64 nxtAddr orest ⋆ (cell64 curAddr v ⋆ R)) m1 := fperm% hm1
    have hcont : ∀ ρ0 : VEnv,
        (∀ i < tmpId, ρ0 i = ρ i) →
        ρ0.get ptrId i64 = some basePtr →
        ArgsEval64 ρ0 tmpId arest vrest →
        LExpr.wp Γ Q X (emitStoreArgs (.var ptrId i64) (idx + 1) arest tmpId k) ρ0 J m1 := by
      intro ρ0 hpres0 hptr0 hrest0
      refine emitStoreArgsAux_wp hptrLt (idx + 1) arest vrest orest tmpId ρ0 J
        (cell64 curAddr v ⋆ R) m1 k htmp hptr0 hrest0 hlen' hm1Next (fun ρ' m' hpres' hm' => ?_)
      refine hk ρ' m' (fun i hi => (hpres' i hi).trans (hpres0 i hi)) ?_
      have hmComb : (cell64 curAddr v ⋆ array64 nxtAddr vrest ⋆ R) m' := fperm% hm'
      dsimp only [curAddr, nxtAddr] at hmComb
      rw [array64_cons, bv64_add_8mul_succ]
      exact hmComb
    unfold emitStoreArgs
    by_cases hidx0 : idx = 0
    · subst hidx0
      simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : curAddr = basePtr := by dsimp only [curAddr]; simp
      rw [h0] at hstOk hm1Eq
      exact ⟨v, basePtr, ha, larg_eval_var_i64 hptr, hstOk,
        hm1Eq.symm ▸ hcont ρ (fun _ _ => rfl) hptr hrest⟩
    · have hbeq : (idx == 0) = false := beq_false_of_ne hidx0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine mkLet1_wp (.add i64) [.var ptrId i64, imm64Arg (BitVec.ofNat 64 (8 * idx))]
        (tmpLVar tmpId i64) _ ρ J m (basePtr, BitVec.ofNat 64 (8 * idx), ()) curAddr rfl ?_ rfl ?_
      · dsimp only [evalArgs]
        rw [larg_eval_var_i64 hptr, larg_eval_imm_i64]
      · have hpres1 : ∀ i < tmpId, (ρ.set tmpId i64 curAddr) i = ρ i :=
          fun i hi => venv_set_ne ρ (Nat.ne_of_lt hi) i64 curAddr
        have ha1 : LArg.eval (ρ.set tmpId i64 curAddr) i64 a = some v := by
          cases a with
          | imm _ _ => exact ha
          | var id ty =>
            have hlt := hbd id ty rfl
            dsimp only [LArg.eval] at ha ⊢
            rw [venv_get_eq_of_eq (hpres1 id hlt)]
            exact ha
        refine ⟨v, curAddr, ha1, eval_tmp_set_i64 ρ tmpId curAddr, hstOk, ?_⟩
        rw [hm1Eq]
        exact hcont (ρ.set tmpId i64 curAddr) hpres1
          (by rw [venv_get_set_ne _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hptrLt htmp)), hptr])
          (argsEval64_congr hpres1 hrest)

private theorem emitStoreArgs_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ptrId : Nat} {basePtr : BitVec 64} (hptrLt : ptrId < 16)
    (args : List LArg) (vals old : List (BitVec 64)) (tmpId : Nat)
    (ρ : VEnv) (J : JEnv) (R : Mem 64 → Prop) (m : Mem 64) (k : LExpr)
    (htmp : 16 ≤ tmpId)
    (hptr : ρ.get ptrId i64 = some basePtr)
    (hargs : ArgsEval64 ρ tmpId args vals)
    (hlen : old.length = vals.length)
    (hm : (array64 basePtr old ⋆ R) m)
    (hk : ∀ ρ' m',
      (∀ i < tmpId, ρ' i = ρ i) →
      (array64 basePtr vals ⋆ R) m' →
      LExpr.wp Γ Q X k ρ' J m') :
    LExpr.wp Γ Q X (emitStoreArgs (.var ptrId i64) 0 args tmpId k) ρ J m := by
  have h0 : basePtr + BitVec.ofNat 64 (8 * 0) = basePtr := by simp
  exact emitStoreArgsAux_wp hptrLt 0 args vals old tmpId ρ J R m k htmp hptr hargs hlen
    (h0.symm ▸ hm) (fun ρ' m' hp hm' => hk ρ' m' hp (h0 ▸ hm'))

/-! ### Modular Operator Helpers (`emitSext64`, `emitConcat`, `emitRep`, Shift/ALU/Misc) -/

private theorem emitSext64LExpr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (w : Nat) (src : LArg) (dst : LVar) (tmpId : Nat) (k : LExpr)
    (ρ : VEnv) (J : JEnv) (m : Mem 64) (x : BitVec 64)
    (hsrc : LArg.eval ρ i64 src = some x)
    (hdstTy : dst.ty = i64)
    (hk : ∀ ρ',
      ρ'.get dst.id i64 = some (limb64Sext64 w x) →
      (∀ i, i ≠ tmpId → i ≠ dst.id → ρ' i = ρ i) →
      LExpr.wp Γ Q X k ρ' J m) :
    LExpr.wp Γ Q X (emitSext64LExpr w src dst tmpId k) ρ J m := by
  unfold emitSext64LExpr
  let pad := BitVec.ofNat 64 (64 - w)
  let sh := x <<< (pad.toNat % 64)
  refine mkLet1_wp (.shl i64) [src, imm64Arg pad] (tmpLVar tmpId i64) _ ρ J m
    (x, pad, ()) sh rfl (by dsimp only [evalArgs]; rw [hsrc, larg_eval_imm_i64]) rfl ?_
  refine mkLet1_wp (.ashr i64) [tmpLArg tmpId i64, imm64Arg pad] dst k
    (ρ.set tmpId i64 sh) J m (sh, pad, ()) (limb64Sext64 w x) hdstTy
    (by dsimp only [evalArgs]; rw [eval_tmp_set_i64, larg_eval_imm_i64]) rfl ?_
  refine hk _ (venv_get_set_i64 _ dst.id _) (fun i hne1 hne2 =>
    (venv_set_ne' _ hne2).trans (venv_set_ne' _ hne1))

private theorem emitConcatLExpr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (w2 : Nat) (hi lo : LArg) (dst : LVar) (tmpId : Nat) (k : LExpr)
    (ρ : VEnv) (J : JEnv) (m : Mem 64) (xHi xLo : BitVec 64)
    (hHi : LArg.eval ρ i64 hi = some xHi)
    (hLo : LArg.eval ρ i64 lo = some xLo)
    (hLoBd : ∀ id ty, lo = .var id ty → id ≠ tmpId)
    (hdstTy : dst.ty = i64)
    (hk : ∀ ρ',
      ρ'.get dst.id i64 = some (limb64Concat w2 xHi xLo) →
      (∀ i, i ≠ tmpId → i ≠ dst.id → ρ' i = ρ i) →
      LExpr.wp Γ Q X k ρ' J m) :
    LExpr.wp Γ Q X (emitConcatLExpr w2 hi lo dst tmpId k) ρ J m := by
  unfold emitConcatLExpr
  unfold limb64Concat at hk
  by_cases hw2 : w2 < 64
  · rw [ite_eq_left_iff.mpr (fun h => absurd hw2 h)]
    rw [ite_eq_left_iff.mpr (fun h => absurd hw2 h)] at hk
    let w2Bv := BitVec.ofNat 64 w2
    let sh := xHi <<< (w2Bv.toNat % 64)
    refine mkLet1_wp (.shl i64) [hi, imm64Arg w2Bv] (tmpLVar tmpId i64) _ ρ J m
      (xHi, w2Bv, ()) sh rfl (by dsimp only [evalArgs]; rw [hHi, larg_eval_imm_i64]) rfl ?_
    have hLo1 : LArg.eval (ρ.set tmpId i64 sh) i64 lo = some xLo := by
      cases lo with
      | imm _ _ => exact hLo
      | var id ty =>
        have hne := hLoBd id ty rfl
        dsimp only [LArg.eval] at hLo ⊢
        rwa [venv_get_set_ne _ hne]
    refine mkLet1_wp (.or i64) [tmpLArg tmpId i64, lo] dst k (ρ.set tmpId i64 sh) J m
      (sh, xLo, ()) (sh ||| xLo) hdstTy
      (by dsimp only [evalArgs]; rw [eval_tmp_set_i64, hLo1]) rfl ?_
    refine hk _ (venv_get_set_i64 _ dst.id _) (fun i hne1 hne2 => ?_)
    rw [venv_set_ne _ hne2, venv_set_ne _ hne1]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hw2)]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hw2)] at hk
    refine mkLet1_wp (.copy i64) [lo] dst k ρ J m (xLo, ()) xLo hdstTy
      (by dsimp only [evalArgs]; rw [hLo]) rfl ?_
    exact hk _ (venv_get_set_i64 ρ dst.id xLo) (fun i _ hne2 => venv_set_ne ρ hne2 i64 xLo)

private theorem emitRepLExpr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (ew : Nat) :
    ∀ (n : Nat) (src : LArg) (dst : LVar) (tmpId : Nat) (k : LExpr)
      (ρ : VEnv) (J : JEnv) (m : Mem 64) (x : BitVec 64),
      LArg.eval ρ i64 src = some x →
      (∀ id ty, src = .var id ty → id < tmpId) →
      dst.ty = i64 →
      dst.id ≤ tmpId →
      (∀ id ty, src = .var id ty → id ≠ dst.id) →
      (∀ ρ',
        ρ'.get dst.id i64 = some (limb64Rep ew n x) →
        (∀ i < tmpId, i ≠ dst.id → ρ' i = ρ i) →
        LExpr.wp Γ Q X k ρ' J m) →
      LExpr.wp Γ Q X (emitRepLExpr ew n src dst tmpId k) ρ J m
  | 0, _, dst, tmpId, k, ρ, J, m, _, _, _, hdstTy, _, _, hk => by
    unfold emitRepLExpr
    unfold limb64Rep at hk
    refine mkLet1_wp (.copy i64) [imm64Arg 0#64] dst k ρ J m (0#64, ()) 0#64 hdstTy rfl rfl ?_
    exact hk _ (venv_get_set_i64 ρ dst.id 0#64) (fun i _ hne => venv_set_ne ρ hne i64 0#64)
  | j + 1, src, dst, tmpId, k, ρ, J, m, x, hsrc, hsrcBd, hdstTy, _, _, hk => by
    unfold emitRepLExpr
    unfold limb64Rep at hk
    refine emitRepLExpr_wp ew j src (tmpLVar tmpId i64) (tmpId + 2) _ ρ J m x hsrc
      (fun id ty h => lt_add_of_lt (hsrcBd id ty h)) rfl (Nat.le_add_right tmpId 2)
      (fun id ty h => Nat.ne_of_lt (hsrcBd id ty h)) (fun ρ1 hgot1 hpres1 => ?_)
    have hsrc1 : LArg.eval ρ1 i64 src = some x := by
      cases src with
      | imm _ _ => exact hsrc
      | var id ty =>
        have hlt := hsrcBd id ty rfl
        dsimp only [LArg.eval] at hsrc ⊢
        rw [venv_get_eq_of_eq (hpres1 id (lt_add_of_lt hlt) (Nat.ne_of_lt hlt))]
        exact hsrc
    refine emitConcatLExpr_wp (ew * j) src (tmpLArg tmpId i64) dst (tmpId + 1) k ρ1 J m
      x (limb64Rep ew j x) hsrc1 (eval_tmp_i64 hgot1)
      (fun id _ h => by cases h; exact Nat.ne_of_lt (Nat.lt_succ_self tmpId)) hdstTy
      (fun ρ2 hgot2 hpres2 => ?_)
    refine hk ρ2 hgot2 (fun i hiLt hneDst => ?_)
    rw [hpres2 i (ne_of_lt_add hiLt) hneDst, hpres1 i (lt_add_of_lt hiLt) (Nat.ne_of_lt hiLt)]

private theorem emitShlOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (w a s dstSlot tmpId : Nat) (k : LExpr) (ρ : VEnv) (J : JEnv) (m : Mem 64)
    (xa xs : BitVec 64)
    (ha : LArg.eval ρ i64 (slotLArg a) = some xa)
    (hs : LArg.eval ρ i64 (slotLArg s) = some xs)
    (haLt : 16 + a < tmpId) (hsLt : 16 + s < tmpId)
    (hk : ∀ ρ',
      ρ'.get (16 + dstSlot) i64 = some (limb64Shl w xa xs) →
      (∀ i < tmpId, i ≠ 16 + dstSlot → ρ' i = ρ i) →
      LExpr.wp Γ Q X k ρ' J m) :
    LExpr.wp Γ Q X (emitWordOpLExpr (.shl w 0 a s) (slotLVar dstSlot) tmpId k) ρ J m := by
  dsimp only [emitWordOpLExpr]
  let c := xs.ult (BitVec.ofNat 64 w)
  let sh := xa <<< (xs.toNat % 64)
  let msk := sh &&& topMask64 w
  refine mkCmp64_wp .ult (slotLArg s) (imm64Arg (BitVec.ofNat 64 w))
    (tmpLVar tmpId .bool) _ ρ J m xs (BitVec.ofNat 64 w) c rfl
    (by dsimp only [evalArgs]; rw [hs, larg_eval_imm_i64]) rfl ?_
  refine mkLet1_wp (.shl i64) [slotLArg a, slotLArg s] (tmpLVar (tmpId + 1) i64) _
    (ρ.set tmpId .bool c) J m (xa, xs, ()) sh rfl
    (by dsimp only [evalArgs]; rw [eval_slot_set_ne ha (Nat.ne_of_lt haLt),
      eval_slot_set_ne hs (Nat.ne_of_lt hsLt)]) rfl ?_
  refine mkLet1_wp (.and i64) [tmpLArg (tmpId + 1) i64, imm64Arg (topMask64 w)]
    (tmpLVar (tmpId + 2) i64) _ ((ρ.set tmpId .bool c).set (tmpId + 1) i64 sh) J m
    (sh, topMask64 w, ()) msk rfl
    (by dsimp only [evalArgs]; rw [eval_tmp_set_i64, larg_eval_imm_i64]) rfl ?_
  let ρ3 := ((ρ.set tmpId .bool c).set (tmpId + 1) i64 sh).set (tmpId + 2) i64 msk
  have hc3 : LArg.eval ρ3 .bool (tmpLArg tmpId .bool) = some c := by
    apply eval_tmp_bool; dsimp only [ρ3]
    rw [venv_get_set_ne _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))),
      venv_get_set_ne _ (Nat.ne_of_lt (Nat.lt_succ_self tmpId))]
    exact venv_get_set_bool ρ tmpId c
  refine mkLet1_wp (.select i64) [tmpLArg tmpId .bool, tmpLArg (tmpId + 2) i64, imm64Arg 0#64]
    (slotLVar dstSlot) k ρ3 J m (c, msk, 0#64, ()) (limb64Shl w xa xs) rfl
    (by dsimp only [evalArgs]; rw [hc3, eval_tmp_set_i64, larg_eval_imm_i64]) rfl ?_
  refine hk _ (venv_get_set_i64 ρ3 (16 + dstSlot) _) (fun i hi hne => ?_)
  dsimp only [ρ3]
  rw [venv_set_ne _ hne, venv_set_ne _ (ne_of_lt_add hi), venv_set_ne _ (ne_of_lt_add hi),
    venv_set_ne _ (Nat.ne_of_lt hi)]

private theorem emitLshrOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (w a s dstSlot tmpId : Nat) (k : LExpr) (ρ : VEnv) (J : JEnv) (m : Mem 64)
    (xa xs : BitVec 64)
    (ha : LArg.eval ρ i64 (slotLArg a) = some xa)
    (hs : LArg.eval ρ i64 (slotLArg s) = some xs)
    (haLt : 16 + a < tmpId) (hsLt : 16 + s < tmpId)
    (hk : ∀ ρ',
      ρ'.get (16 + dstSlot) i64 = some (limb64Lshr w xa xs) →
      (∀ i < tmpId, i ≠ 16 + dstSlot → ρ' i = ρ i) →
      LExpr.wp Γ Q X k ρ' J m) :
    LExpr.wp Γ Q X (emitWordOpLExpr (.lshr w 0 a s) (slotLVar dstSlot) tmpId k) ρ J m := by
  dsimp only [emitWordOpLExpr]
  let c := xs.ult (BitVec.ofNat 64 w)
  let sh := xa >>> (xs.toNat % 64)
  refine mkCmp64_wp .ult (slotLArg s) (imm64Arg (BitVec.ofNat 64 w))
    (tmpLVar tmpId .bool) _ ρ J m xs (BitVec.ofNat 64 w) c rfl
    (by dsimp only [evalArgs]; rw [hs, larg_eval_imm_i64]) rfl ?_
  refine mkLet1_wp (.lshr i64) [slotLArg a, slotLArg s] (tmpLVar (tmpId + 1) i64) _
    (ρ.set tmpId .bool c) J m (xa, xs, ()) sh rfl
    (by dsimp only [evalArgs]; rw [eval_slot_set_ne ha (Nat.ne_of_lt haLt),
      eval_slot_set_ne hs (Nat.ne_of_lt hsLt)]) rfl ?_
  let ρ2 := (ρ.set tmpId .bool c).set (tmpId + 1) i64 sh
  have hc2 : LArg.eval ρ2 .bool (tmpLArg tmpId .bool) = some c := by
    apply eval_tmp_bool; dsimp only [ρ2]
    rw [venv_get_set_ne _ (Nat.ne_of_lt (Nat.lt_succ_self tmpId))]
    exact venv_get_set_bool ρ tmpId c
  refine mkLet1_wp (.select i64) [tmpLArg tmpId .bool, tmpLArg (tmpId + 1) i64, imm64Arg 0#64]
    (slotLVar dstSlot) k ρ2 J m (c, sh, 0#64, ()) (limb64Lshr w xa xs) rfl
    (by dsimp only [evalArgs]; rw [hc2, eval_tmp_set_i64, larg_eval_imm_i64]) rfl ?_
  refine hk _ (venv_get_set_i64 ρ2 (16 + dstSlot) _) (fun i hi hne => ?_)
  dsimp only [ρ2]
  rw [venv_set_ne _ hne, venv_set_ne _ (ne_of_lt_add hi), venv_set_ne _ (Nat.ne_of_lt hi)]

private theorem emitAshrOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (w a s dstSlot tmpId : Nat) (k : LExpr) (ρ : VEnv) (J : JEnv) (m : Mem 64)
    (xa xs : BitVec 64)
    (ha : LArg.eval ρ i64 (slotLArg a) = some xa)
    (hs : LArg.eval ρ i64 (slotLArg s) = some xs)
    (hsLt : 16 + s < tmpId)
    (hk : ∀ ρ',
      ρ'.get (16 + dstSlot) i64 = some (limb64Ashr w xa xs) →
      (∀ i < tmpId, i ≠ 16 + dstSlot → ρ' i = ρ i) →
      LExpr.wp Γ Q X k ρ' J m) :
    LExpr.wp Γ Q X (emitWordOpLExpr (.ashr w 0 a s) (slotLVar dstSlot) tmpId k) ρ J m := by
  dsimp only [emitWordOpLExpr]
  by_cases hw0 : w = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte]
    refine mkLet1_wp (.copy i64) [imm64Arg 0#64] (slotLVar dstSlot) k ρ J m
      (0#64, ()) 0#64 rfl rfl rfl ?_
    exact hk _ (by simpa [limb64Ashr] using venv_get_set_i64 ρ (16 + dstSlot) 0#64)
      (fun i _ hne => venv_set_ne ρ hne i64 0#64)
  · have hne0 : (w == 0) = false := beq_false_of_ne hw0
    rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
    let sx := limb64Sext64 w xa
    let c := xs.ult (BitVec.ofNat 64 w)
    let eff := if c then xs else 63#64
    let ash := sx.sshiftRight (eff.toNat % 64)
    refine emitSext64LExpr_wp w (slotLArg a) (tmpLVar tmpId i64) (tmpId + 1) _ ρ J m xa
      ha rfl (fun ρ1 hsx1 hpres1 => ?_)
    have hs1 : LArg.eval ρ1 i64 (slotLArg s) = some xs := by
      dsimp only [slotLArg, LArg.eval] at hs ⊢
      rwa [venv_get_eq_of_eq (hpres1 (16 + s) (ne_of_lt_add hsLt) (Nat.ne_of_lt hsLt))]
    refine mkCmp64_wp .ult (slotLArg s) (imm64Arg (BitVec.ofNat 64 w))
      (tmpLVar (tmpId + 2) .bool) _ ρ1 J m xs (BitVec.ofNat 64 w) c rfl
      (by dsimp only [evalArgs]; rw [hs1, larg_eval_imm_i64]) rfl ?_
    refine mkLet1_wp (.select i64) [tmpLArg (tmpId + 2) .bool, slotLArg s, imm64Arg 63#64]
      (tmpLVar (tmpId + 3) i64) _ (ρ1.set (tmpId + 2) .bool c) J m (c, xs, 63#64, ()) eff rfl
      (by dsimp only [evalArgs]; rw [eval_tmp_set_bool, eval_slot_set_ne hs1 (ne_of_lt_add hsLt),
        larg_eval_imm_i64]) rfl ?_
    let ρ3 := (ρ1.set (tmpId + 2) .bool c).set (tmpId + 3) i64 eff
    have hsx3 : LArg.eval ρ3 i64 (tmpLArg tmpId i64) = some sx := by
      apply eval_tmp_i64; dsimp only [ρ3]
      rw [venv_get_set_ne _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))),
        venv_get_set_ne _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide)))]
      exact hsx1
    refine mkLet1_wp (.ashr i64) [tmpLArg tmpId i64, tmpLArg (tmpId + 3) i64]
      (tmpLVar (tmpId + 4) i64) _ ρ3 J m (sx, eff, ()) ash rfl
      (by dsimp only [evalArgs]; rw [hsx3, eval_tmp_set_i64]) rfl ?_
    refine mkLet1_wp (.and i64) [tmpLArg (tmpId + 4) i64, imm64Arg (topMask64 w)]
      (slotLVar dstSlot) k (ρ3.set (tmpId + 4) i64 ash) J m
      (ash, topMask64 w, ()) (limb64Ashr w xa xs) rfl
      (by dsimp only [evalArgs]; rw [eval_tmp_set_i64, larg_eval_imm_i64])
      (by unfold limb64Ashr; rw [hne0]; rfl) ?_
    refine hk _ (venv_get_set_i64 _ (16 + dstSlot) _) (fun i hi hne => ?_)
    refine Eq.trans ?_ (hpres1 i (ne_of_lt_add hi) (Nat.ne_of_lt hi))
    dsimp only [ρ3]
    rw [venv_set_ne _ hne, venv_set_ne _ (ne_of_lt_add hi), venv_set_ne _ (ne_of_lt_add hi),
      venv_set_ne _ (ne_of_lt_add hi)]

private theorem emitSltOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (w a b dstSlot tmpId : Nat) (k : LExpr) (ρ : VEnv) (J : JEnv) (m : Mem 64)
    (xa xb : BitVec 64)
    (hWfA : w ≠ 0 → LArg.eval ρ i64 (slotLArg a) = some xa)
    (hWfB : w ≠ 0 → LArg.eval ρ i64 (slotLArg b) = some xb)
    (hbLt : 16 + b < tmpId)
    (hk : ∀ ρ',
      ρ'.get (16 + dstSlot) i64 = some (limb64Slt w xa xb) →
      (∀ i < tmpId, i ≠ 16 + dstSlot → ρ' i = ρ i) →
      LExpr.wp Γ Q X k ρ' J m) :
    LExpr.wp Γ Q X (emitWordOpLExpr (.slt w a b) (slotLVar dstSlot) tmpId k) ρ J m := by
  dsimp only [emitWordOpLExpr]
  by_cases hw0 : w = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte]
    refine mkLet1_wp (.copy i64) [imm64Arg 0#64] (slotLVar dstSlot) k ρ J m
      (0#64, ()) 0#64 rfl rfl rfl ?_
    exact hk _ (by simpa [limb64Slt] using venv_get_set_i64 ρ (16 + dstSlot) 0#64)
      (fun i _ hne => venv_set_ne ρ hne i64 0#64)
  · have hne0 : (w == 0) = false := beq_false_of_ne hw0
    rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
    let sxa := limb64Sext64 w xa; let sxb := limb64Sext64 w xb
    refine emitSext64LExpr_wp w (slotLArg a) (tmpLVar tmpId i64) (tmpId + 1) _ ρ J m xa
      (hWfA hw0) rfl (fun ρ1 hsxa1 hpres1 => ?_)
    have hb1 : LArg.eval ρ1 i64 (slotLArg b) = some xb := by
      have hb := hWfB hw0
      dsimp only [slotLArg, LArg.eval] at hb ⊢
      rwa [venv_get_eq_of_eq (hpres1 (16 + b) (ne_of_lt_add hbLt) (Nat.ne_of_lt hbLt))]
    refine emitSext64LExpr_wp w (slotLArg b) (tmpLVar (tmpId + 2) i64) (tmpId + 3) _ ρ1 J m xb
      hb1 rfl (fun ρ2 hsxb2 hpres2 => ?_)
    have hsxa2 : LArg.eval ρ2 i64 (tmpLArg tmpId i64) = some sxa := by
      apply eval_tmp_i64
      rw [venv_get_eq_of_eq (hpres2 tmpId
        (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide)))
        (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))))]
      exact hsxa1
    refine mkCmp64_wp .slt (tmpLArg tmpId i64) (tmpLArg (tmpId + 2) i64)
      (tmpLVar (tmpId + 4) .bool) _ ρ2 J m sxa sxb (sxa.slt sxb) rfl
      (by dsimp only [evalArgs]; rw [hsxa2, eval_tmp_i64 hsxb2]) rfl ?_
    refine mkLet1_wp (.ofBool 64) [tmpLArg (tmpId + 4) .bool] (slotLVar dstSlot) k
      (ρ2.set (tmpId + 4) .bool (sxa.slt sxb)) J m
      (sxa.slt sxb, ()) (limb64Slt w xa xb) rfl
      (by dsimp only [evalArgs]; rw [eval_tmp_set_bool])
      (by unfold limb64Slt; rw [hne0]; rfl) ?_
    refine hk _ (venv_get_set_i64 _ (16 + dstSlot) _) (fun i hi hne => ?_)
    refine Eq.trans ?_ ((hpres2 i (ne_of_lt_add hi) (ne_of_lt_add hi)).trans
      (hpres1 i (ne_of_lt_add hi) (Nat.ne_of_lt hi)))
    rw [venv_set_ne _ hne, venv_set_ne _ (ne_of_lt_add hi)]

/-- Slot-environment agreement between named `ρ : VEnv` and `env : Array (Σ w : Nat, BitVec w)`. -/
private def SlotEnvOk (ρ : VEnv) (env : Array (Σ w : Nat, BitVec w))
    (widths : Array Nat) : Prop :=
  env.size = widths.size ∧
  ∀ s w, checkSlotWidth widths s w = true → w ≤ 64 →
    ρ.get (16 + s) i64 = some (encode64 (lookupBv env w s))

private def env64OfVEnv (ρ : VEnv) (n : Nat) : Array (BitVec 64) :=
  Array.ofFn (n := n) fun i => (ρ.get (16 + i.val) i64).getD 0#64

private theorem env64OfVEnv_getD {ρ : VEnv} {n s : Nat} {v : BitVec 64}
    (hs : s < n) (h : ρ.get (16 + s) i64 = some v) :
    (env64OfVEnv ρ n).getD s 0#64 = v := by
  unfold env64OfVEnv
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hs, h]

private theorem checkSlotWidth_lt {widths : Array Nat} {s w : Nat}
    (h : checkSlotWidth widths s w = true) : s < widths.size := by
  unfold checkSlotWidth at h
  by_cases hs : s < widths.size
  · exact hs
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hs)] at h
    cases h

private theorem slotEnvOk_evalSlot {ρ : VEnv} {env : Array (Σ w : Nat, BitVec w)}
    {widths : Array Nat} (hok : SlotEnvOk ρ env widths) {s w : Nat}
    (hsw : checkSlotWidth widths s w = true) (hw : w ≤ 64) :
    LArg.eval ρ i64 (slotLArg s) = some (encode64 (lookupBv env w s)) ∧
    16 + s < 16 + widths.size :=
  ⟨larg_eval_var_i64 (hok.2 s w hsw hw),
    Nat.add_lt_add_left (checkSlotWidth_lt hsw) 16⟩

/-- Single-statement `LExpr.wp` soundness across all 20 `WordOp` constructors. -/
private theorem emitWordOpLExpr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {widths : Array Nat} {env : Array (Σ w : Nat, BitVec w)}
    (op : WordOp) (tmpId : Nat) (k : LExpr) (ρ : VEnv) (J : JEnv) (m : Mem 64)
    (hok : SlotEnvOk ρ env widths)
    (hWf : checkWordOpWf widths op = true)
    (hLe : checkWordOpLe64 op = true)
    (htmp : 16 + widths.size < tmpId)
    (hk : ∀ ρ',
      SlotEnvOk ρ' (env.push ⟨op.outWidth, evalWordOp env op⟩) (widths.push op.outWidth) →
      (∀ i < 16 + widths.size, ρ' i = ρ i) →
      LExpr.wp Γ Q X k ρ' J m) :
    LExpr.wp Γ Q X (emitWordOpLExpr op (slotLVar widths.size) tmpId k) ρ J m := by
  let env64 := env64OfVEnv ρ widths.size
  have hEnv64 : ∀ s w, checkSlotWidth widths s w = true → w ≤ 64 →
      env64.getD s 0#64 = encode64 (lookupBv env w s) := fun s w hsw hw =>
    env64OfVEnv_getD (checkSlotWidth_lt hsw) (hok.2 s w hsw hw)
  have hModel := evalLimbModel_eq_evalBitIntModel widths env env64 op hWf hLe hEnv64
  have hFinish : ∀ ρ' : VEnv,
      ρ'.get (16 + widths.size) i64 = some (evalLimbModel env64 op) →
      (∀ i < tmpId, i ≠ 16 + widths.size → ρ' i = ρ i) →
      LExpr.wp Γ Q X k ρ' J m := by
    intro ρ' hDst hPres
    rw [hModel] at hDst
    refine hk ρ' ⟨by simp [hok.1], fun s w hsw hw => ?_⟩
      (fun i hi => hPres i (Nat.lt_trans hi htmp) (Nat.ne_of_lt hi))
    have hsLt : s < (widths.push op.outWidth).size := checkSlotWidth_lt hsw
    rw [Array.size_push] at hsLt
    by_cases hEq : s = widths.size
    · subst hEq
      unfold checkSlotWidth at hsw
      rw [Array.getElem?_push_size, beq_iff_eq] at hsw
      subst hsw
      unfold lookupBv
      rw [← hok.1, Array.getElem?_push_size]
      dsimp only [evalBitIntModel] at hDst
      simpa [hok.1] using hDst
    · have hsOld : s < widths.size := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hsLt) hEq
      have hsEnv : s < env.size := hok.1.symm ▸ hsOld
      have hswOld : checkSlotWidth widths s w = true := by
        unfold checkSlotWidth at hsw ⊢
        rw [Array.getElem?_push_lt hsOld] at hsw
        rwa [Array.getElem?_eq_getElem hsOld]
      have hlk : lookupBv (env.push ⟨op.outWidth, evalWordOp env op⟩) w s = lookupBv env w s := by
        unfold lookupBv
        rw [Array.getElem?_push_lt hsEnv, Array.getElem?_eq_getElem hsEnv]
      have h16sLt : 16 + s < 16 + widths.size := Nat.add_lt_add_left hsOld 16
      rw [hlk, venv_get_eq_of_eq (hPres (16 + s) (Nat.lt_trans h16sLt htmp) (Nat.ne_of_lt h16sLt))]
      exact hok.2 s w hswOld hw
  have hRead : ∀ {s w : Nat}, checkSlotWidth widths s w = true → w ≤ 64 →
      LArg.eval ρ i64 (slotLArg s) = some (env64.getD s 0#64) := fun {s w} hsw hw => by
    rw [hEnv64 s w hsw hw]
    exact (slotEnvOk_evalSlot hok hsw hw).1
  cases op with
  | const w val =>
    unfold emitWordOpLExpr
    refine mkLet1_wp (.copy i64) [imm64Arg (limb64Const val)] (slotLVar widths.size) k ρ J m
      (limb64Const val, ()) (limb64Const val) rfl rfl rfl ?_
    exact hFinish _ (venv_get_set_i64 ρ (16 + widths.size) _)
      (fun i _ hne => venv_set_ne ρ hne i64 _)
  | not w a =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64,
      WordOp.outWidth] at hWf hLe hFinish ⊢
    have ha := hRead hWf (of_decide_eq_true hLe)
    let xa := env64.getD a 0#64
    refine mkLet1_wp (.not i64) [slotLArg a] (tmpLVar tmpId i64) _ ρ J m (xa, ()) (~~~xa) rfl
      (by dsimp only [evalArgs]; rw [ha]) rfl ?_
    refine mkLet1_wp (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 w)]
      (slotLVar widths.size) k (ρ.set tmpId i64 (~~~xa)) J m
      (~~~xa, topMask64 w, ()) (limb64Not w xa) rfl
      (by dsimp only [evalArgs]; rw [eval_tmp_set_i64, larg_eval_imm_i64]) rfl ?_
    refine hFinish _ (venv_get_set_i64 _ (16 + widths.size) _) (fun i hi hne =>
      (venv_set_ne' _ hne).trans (venv_set_ne' _ (Nat.ne_of_lt hi)))
  | and w a b =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64,
      WordOp.outWidth] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hLe
    refine mkLet1_wp (.and i64) [slotLArg a, slotLArg b] (slotLVar widths.size) k ρ J m
      (env64.getD a 0#64, env64.getD b 0#64, ()) _ rfl
      (by dsimp only [evalArgs]; rw [hRead hWf.1 hw, hRead hWf.2 hw]) rfl ?_
    exact hFinish _ (venv_get_set_i64 ρ (16 + widths.size) _)
      (fun i _ hne => venv_set_ne ρ hne i64 _)
  | or w a b =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64,
      WordOp.outWidth] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hLe
    refine mkLet1_wp (.or i64) [slotLArg a, slotLArg b] (slotLVar widths.size) k ρ J m
      (env64.getD a 0#64, env64.getD b 0#64, ()) _ rfl
      (by dsimp only [evalArgs]; rw [hRead hWf.1 hw, hRead hWf.2 hw]) rfl ?_
    exact hFinish _ (venv_get_set_i64 ρ (16 + widths.size) _)
      (fun i _ hne => venv_set_ne ρ hne i64 _)
  | xor w a b =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64,
      WordOp.outWidth] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hLe
    refine mkLet1_wp (.xor i64) [slotLArg a, slotLArg b] (slotLVar widths.size) k ρ J m
      (env64.getD a 0#64, env64.getD b 0#64, ()) _ rfl
      (by dsimp only [evalArgs]; rw [hRead hWf.1 hw, hRead hWf.2 hw]) rfl ?_
    exact hFinish _ (venv_get_set_i64 ρ (16 + widths.size) _)
      (fun i _ hne => venv_set_ne ρ hne i64 _)
  | add w a b =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64,
      WordOp.outWidth] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hLe
    let xa := env64.getD a 0#64; let xb := env64.getD b 0#64
    refine mkLet1_wp (.add i64) [slotLArg a, slotLArg b] (tmpLVar tmpId i64) _ ρ J m
      (xa, xb, ()) (xa + xb) rfl
      (by dsimp only [evalArgs]; rw [hRead hWf.1 hw, hRead hWf.2 hw]) rfl ?_
    refine mkLet1_wp (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 w)]
      (slotLVar widths.size) k (ρ.set tmpId i64 (xa + xb)) J m
      (xa + xb, topMask64 w, ()) (limb64Add w xa xb) rfl
      (by dsimp only [evalArgs]; rw [eval_tmp_set_i64, larg_eval_imm_i64]) rfl ?_
    refine hFinish _ (venv_get_set_i64 _ (16 + widths.size) _) (fun i hi hne =>
      (venv_set_ne' _ hne).trans (venv_set_ne' _ (Nat.ne_of_lt hi)))
  | sub w a b =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64,
      WordOp.outWidth] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hLe
    let xa := env64.getD a 0#64; let xb := env64.getD b 0#64
    refine mkLet1_wp (.sub i64) [slotLArg a, slotLArg b] (tmpLVar tmpId i64) _ ρ J m
      (xa, xb, ()) (xa - xb) rfl
      (by dsimp only [evalArgs]; rw [hRead hWf.1 hw, hRead hWf.2 hw]) rfl ?_
    refine mkLet1_wp (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 w)]
      (slotLVar widths.size) k (ρ.set tmpId i64 (xa - xb)) J m
      (xa - xb, topMask64 w, ()) (limb64Sub w xa xb) rfl
      (by dsimp only [evalArgs]; rw [eval_tmp_set_i64, larg_eval_imm_i64]) rfl ?_
    refine hFinish _ (venv_get_set_i64 _ (16 + widths.size) _) (fun i hi hne =>
      (venv_set_ne' _ hne).trans (venv_set_ne' _ (Nat.ne_of_lt hi)))
  | mul w a b =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64,
      WordOp.outWidth] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hLe
    let xa := env64.getD a 0#64; let xb := env64.getD b 0#64
    refine mkLet1_wp (.mul i64) [slotLArg a, slotLArg b] (tmpLVar tmpId i64) _ ρ J m
      (xa, xb, ()) (xa * xb) rfl
      (by dsimp only [evalArgs]; rw [hRead hWf.1 hw, hRead hWf.2 hw]) rfl ?_
    refine mkLet1_wp (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 w)]
      (slotLVar widths.size) k (ρ.set tmpId i64 (xa * xb)) J m
      (xa * xb, topMask64 w, ()) (limb64Mul w xa xb) rfl
      (by dsimp only [evalArgs]; rw [eval_tmp_set_i64, larg_eval_imm_i64]) rfl ?_
    refine hFinish _ (venv_get_set_i64 _ (16 + widths.size) _) (fun i hi hne =>
      (venv_set_ne' _ hne).trans (venv_set_ne' _ (Nat.ne_of_lt hi)))
  | shl w nw a s =>
    dsimp only [evalLimbModel, checkWordOpWf, checkWordOpLe64] at hWf hLe hFinish
    rw [Bool.and_eq_true] at hWf hLe
    exact emitShlOp_wp w a s widths.size tmpId k ρ J m _ _
      (hRead hWf.1 (of_decide_eq_true hLe.1)) (hRead hWf.2 (of_decide_eq_true hLe.2))
      (Nat.lt_trans (Nat.add_lt_add_left (checkSlotWidth_lt hWf.1) 16) htmp)
      (Nat.lt_trans (Nat.add_lt_add_left (checkSlotWidth_lt hWf.2) 16) htmp) hFinish
  | lshr w nw a s =>
    dsimp only [evalLimbModel, checkWordOpWf, checkWordOpLe64] at hWf hLe hFinish
    rw [Bool.and_eq_true] at hWf hLe
    exact emitLshrOp_wp w a s widths.size tmpId k ρ J m _ _
      (hRead hWf.1 (of_decide_eq_true hLe.1)) (hRead hWf.2 (of_decide_eq_true hLe.2))
      (Nat.lt_trans (Nat.add_lt_add_left (checkSlotWidth_lt hWf.1) 16) htmp)
      (Nat.lt_trans (Nat.add_lt_add_left (checkSlotWidth_lt hWf.2) 16) htmp) hFinish
  | ashr w nw a s =>
    dsimp only [evalLimbModel, checkWordOpWf, checkWordOpLe64] at hWf hLe hFinish
    rw [Bool.and_eq_true] at hWf hLe
    exact emitAshrOp_wp w a s widths.size tmpId k ρ J m _ _
      (hRead hWf.1 (of_decide_eq_true hLe.1)) (hRead hWf.2 (of_decide_eq_true hLe.2))
      (Nat.lt_trans (Nat.add_lt_add_left (checkSlotWidth_lt hWf.2) 16) htmp) hFinish
  | eq w a b =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hLe
    let xa := env64.getD a 0#64; let xb := env64.getD b 0#64
    refine mkCmp64_wp .eq (slotLArg a) (slotLArg b) (tmpLVar tmpId .bool) _ ρ J m
      xa xb (decide (xa = xb)) rfl
      (by dsimp only [evalArgs]; rw [hRead hWf.1 hw, hRead hWf.2 hw]) rfl ?_
    refine mkLet1_wp (.ofBool 64) [tmpLArg tmpId .bool] (slotLVar widths.size) k
      (ρ.set tmpId .bool (decide (xa = xb))) J m
      (decide (xa = xb), ()) (limb64Eq xa xb) rfl
      (by dsimp only [evalArgs]; rw [eval_tmp_set_bool]) rfl ?_
    refine hFinish _ (venv_get_set_i64 _ (16 + widths.size) _) (fun i hi hne =>
      (venv_set_ne' _ hne).trans (venv_set_ne' _ (Nat.ne_of_lt hi)))
  | ult w a b =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hLe
    let xa := env64.getD a 0#64; let xb := env64.getD b 0#64
    refine mkCmp64_wp .ult (slotLArg a) (slotLArg b) (tmpLVar tmpId .bool) _ ρ J m
      xa xb (xa.ult xb) rfl
      (by dsimp only [evalArgs]; rw [hRead hWf.1 hw, hRead hWf.2 hw]) rfl ?_
    refine mkLet1_wp (.ofBool 64) [tmpLArg tmpId .bool] (slotLVar widths.size) k
      (ρ.set tmpId .bool (xa.ult xb)) J m
      (xa.ult xb, ()) (limb64Ult xa xb) rfl
      (by dsimp only [evalArgs]; rw [eval_tmp_set_bool]) rfl ?_
    refine hFinish _ (venv_get_set_i64 _ (16 + widths.size) _) (fun i hi hne =>
      (venv_set_ne' _ hne).trans (venv_set_ne' _ (Nat.ne_of_lt hi)))
  | slt w a b =>
    dsimp only [evalLimbModel, checkWordOpWf, checkWordOpLe64] at hWf hLe hFinish
    rw [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hLe
    exact emitSltOp_wp w a b widths.size tmpId k ρ J m _ _
      (fun _ => hRead hWf.1 hw) (fun _ => hRead hWf.2 hw)
      (Nat.lt_trans (Nat.add_lt_add_left (checkSlotWidth_lt hWf.2) 16) htmp) hFinish
  | extract aw lo len a =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hLe
    have ha := hRead hWf (of_decide_eq_true hLe.1)
    let xa := env64.getD a 0#64
    by_cases hlo : lo < 64
    · rw [ite_eq_left_iff.mpr (fun h => absurd hlo h)]
      let loBv := BitVec.ofNat 64 lo
      let sh := xa >>> (loBv.toNat % 64)
      refine mkLet1_wp (.lshr i64) [slotLArg a, imm64Arg loBv] (tmpLVar tmpId i64) _ ρ J m
        (xa, loBv, ()) sh rfl (by dsimp only [evalArgs]; rw [ha, larg_eval_imm_i64]) rfl ?_
      refine mkLet1_wp (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 len)]
        (slotLVar widths.size) k (ρ.set tmpId i64 sh) J m
        (sh, topMask64 len, ()) (limb64Extract lo len xa) rfl
        (by dsimp only [evalArgs]; rw [eval_tmp_set_i64, larg_eval_imm_i64])
        (by unfold limb64Extract; rw [ite_eq_left_iff.mpr (fun h => absurd hlo h)]; rfl) ?_
      refine hFinish _ (venv_get_set_i64 _ (16 + widths.size) _) (fun i hi hne =>
        (venv_set_ne' _ hne).trans (venv_set_ne' _ (Nat.ne_of_lt hi)))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hlo)]
      refine mkLet1_wp (.copy i64) [imm64Arg 0#64] (slotLVar widths.size) k ρ J m
        (0#64, ()) (limb64Extract lo len xa) rfl rfl
        (by unfold limb64Extract; rw [ite_eq_right_iff.mpr (fun h => absurd h hlo)]; rfl) ?_
      exact hFinish _ (venv_get_set_i64 ρ (16 + widths.size) _)
        (fun i _ hne => venv_set_ne ρ hne i64 _)
  | concat w1 w2 hi lo =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hWf
    have hsum : w1 + w2 ≤ 64 := of_decide_eq_true hLe
    have hLoLt : 16 + lo < tmpId :=
      Nat.lt_trans (Nat.add_lt_add_left (checkSlotWidth_lt hWf.2) 16) htmp
    refine emitConcatLExpr_wp w2 (slotLArg hi) (slotLArg lo) (slotLVar widths.size) tmpId k ρ J m
      (env64.getD hi 0#64) (env64.getD lo 0#64)
      (hRead hWf.1 (Nat.le_trans (Nat.le_add_right w1 w2) hsum))
      (hRead hWf.2 (Nat.le_trans (Nat.le_add_left w2 w1) hsum))
      (fun id _ h => by cases h; exact Nat.ne_of_lt hLoLt) rfl (fun ρ1 hgot1 hpres1 => ?_)
    exact hFinish ρ1 hgot1 (fun i hiLt hne => hpres1 i (Nat.ne_of_lt hiLt) hne)
  | zext aw w' a =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hLe
    refine mkLet1_wp (.and i64) [slotLArg a, imm64Arg (topMask64 w')] (slotLVar widths.size) k ρ J m
      (env64.getD a 0#64, topMask64 w', ()) (limb64Zext w' (env64.getD a 0#64)) rfl
      (by dsimp only [evalArgs]; rw [hRead hWf (of_decide_eq_true hLe.1), larg_eval_imm_i64]) rfl ?_
    exact hFinish _ (venv_get_set_i64 ρ (16 + widths.size) _)
      (fun i _ hne => venv_set_ne ρ hne i64 _)
  | sext aw w' a =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64] at hWf hLe hFinish ⊢
    rw [Bool.and_eq_true] at hLe
    by_cases haw0 : aw = 0
    · subst haw0
      simp only [beq_self_eq_true, ↓reduceIte]
      refine mkLet1_wp (.copy i64) [imm64Arg 0#64] (slotLVar widths.size) k ρ J m
        (0#64, ()) 0#64 rfl rfl rfl ?_
      exact hFinish _ (by simpa [limb64Sext] using venv_get_set_i64 ρ (16 + widths.size) 0#64)
        (fun i _ hne => venv_set_ne ρ hne i64 0#64)
    · have hne0 : (aw == 0) = false := beq_false_of_ne haw0
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      let xa := env64.getD a 0#64
      refine emitSext64LExpr_wp aw (slotLArg a) (tmpLVar tmpId i64) (tmpId + 1) _ ρ J m xa
        (hRead hWf (of_decide_eq_true hLe.1)) rfl (fun ρ1 hsx1 hpres1 => ?_)
      refine mkLet1_wp (.and i64) [tmpLArg tmpId i64, imm64Arg (topMask64 w')]
        (slotLVar widths.size) k ρ1 J m (limb64Sext64 aw xa, topMask64 w', ())
        (limb64Sext aw w' xa) rfl
        (by dsimp only [evalArgs]; rw [eval_tmp_i64 hsx1, larg_eval_imm_i64])
        (by unfold limb64Sext; rw [hne0]; rfl) ?_
      refine hFinish _ (venv_get_set_i64 ρ1 (16 + widths.size) _) (fun i hi hne =>
        (venv_set_ne' _ hne).trans (hpres1 i (ne_of_lt_add hi) (Nat.ne_of_lt hi)))
  | rep ew n a =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64,
      WordOp.outWidth] at hWf hLe hFinish ⊢
    have hprod : ew * n ≤ 64 := of_decide_eq_true hLe
    have haLt : a < widths.size := checkSlotWidth_lt hWf
    by_cases hn0 : n = 0
    · subst hn0
      unfold emitRepLExpr
      refine mkLet1_wp (.copy i64) [imm64Arg 0#64] (slotLVar widths.size) k ρ J m
        (0#64, ()) 0#64 rfl rfl rfl ?_
      exact hFinish _ (by simpa [limb64Rep] using venv_get_set_i64 ρ (16 + widths.size) 0#64)
        (fun i _ hne => venv_set_ne ρ hne i64 0#64)
    · have hewLe : ew ≤ 64 :=
        Nat.le_trans (by simpa using Nat.mul_le_mul_left ew (Nat.pos_of_ne_zero hn0)) hprod
      have ha16Lt : 16 + a < 16 + widths.size := Nat.add_lt_add_left haLt 16
      refine emitRepLExpr_wp ew n (slotLArg a) (slotLVar widths.size) tmpId k ρ J m
        (env64.getD a 0#64) (hRead hWf hewLe)
        (fun id _ h => by cases h; exact Nat.lt_trans ha16Lt htmp) rfl (Nat.le_of_lt htmp)
        (fun id _ h => by cases h; exact Nat.ne_of_lt ha16Lt) hFinish
  | ite w c t f =>
    dsimp only [emitWordOpLExpr, evalLimbModel, checkWordOpWf, checkWordOpLe64,
      WordOp.outWidth] at hWf hLe hFinish ⊢
    simp only [Bool.and_eq_true] at hWf
    have hw : w ≤ 64 := of_decide_eq_true hLe
    have ht := hRead hWf.1.2 hw; have hf := hRead hWf.2 hw
    have htLt : 16 + t < tmpId :=
      Nat.lt_trans (Nat.add_lt_add_left (checkSlotWidth_lt hWf.1.2) 16) htmp
    have hfLt : 16 + f < tmpId :=
      Nat.lt_trans (Nat.add_lt_add_left (checkSlotWidth_lt hWf.2) 16) htmp
    let xc := env64.getD c 0#64; let xt := env64.getD t 0#64; let xf := env64.getD f 0#64
    let cond := decide (xc = 1#64)
    refine mkCmp64_wp .eq (slotLArg c) (imm64Arg 1#64) (tmpLVar tmpId .bool) _ ρ J m
      xc 1#64 cond rfl
      (by dsimp only [evalArgs]; rw [hRead hWf.1.1 (by decide), larg_eval_imm_i64]) rfl ?_
    refine mkLet1_wp (.select i64) [tmpLArg tmpId .bool, slotLArg t, slotLArg f]
      (slotLVar widths.size) k (ρ.set tmpId .bool cond) J m
      (cond, xt, xf, ()) (limb64Ite xc xt xf) rfl
      (by dsimp only [evalArgs]; rw [eval_tmp_set_bool,
        eval_slot_set_ne ht (Nat.ne_of_lt htLt), eval_slot_set_ne hf (Nat.ne_of_lt hfLt)]) rfl ?_
    refine hFinish _ (venv_get_set_i64 _ (16 + widths.size) _) (fun i hi hne =>
      (venv_set_ne' _ hne).trans (venv_set_ne' _ (Nat.ne_of_lt hi)))

/-! ## 3. Statement-List, Initial Environment, & Multi-Domain NBA `LExpr.wp` Lemmas -/

private theorem emitWordOpsLExpr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ (ops : List WordOp) (slot0 : Nat) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
      (widthsF : Array Nat) (tmpId : Nat) (k : LExpr) (ρ : VEnv) (J : JEnv) (m : Mem 64),
      slot0 = widths.size →
      SlotEnvOk ρ env widths →
      checkWordOpsWf widths ops = some widthsF →
      ops.all checkWordOpLe64 = true →
      16 + widths.size + ops.length < tmpId →
      (∀ ρ',
        SlotEnvOk ρ' (evalWordOps env ops) widthsF →
        (∀ i < 16 + widths.size, ρ' i = ρ i) →
        LExpr.wp Γ Q X k ρ' J m) →
      LExpr.wp Γ Q X (emitWordOpsLExpr slot0 ops tmpId k) ρ J m
  | [], _, widths, env, widthsF, _, k, ρ, J, m, _, hok, hwf, _, _, hk => by
    simp only [checkWordOpsWf, Option.some.injEq] at hwf
    subst hwf
    exact hk ρ hok (fun _ _ => rfl)
  | op :: rest, slot0, widths, env, widthsF, tmpId, k, ρ, J, m, hslot, hok, hwf, hle, htmp, hk => by
    subst hslot
    unfold checkWordOpsWf at hwf
    simp only [List.all_cons, Bool.and_eq_true] at hle
    by_cases hopWf : checkWordOpWf widths op = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hopWf h)] at hwf
      unfold emitWordOpsLExpr
      have htmp0 : 16 + widths.size < tmpId :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ (op :: rest).length) htmp
      refine emitWordOpLExpr_wp op tmpId _ ρ J m hok hopWf hle.1 htmp0
        (fun ρ1 hok1 hpres1 => ?_)
      have htmp1 : 16 + (widths.push op.outWidth).size + rest.length < tmpId := by
        rw [List.length_cons] at htmp
        rw [Array.size_push, ← Nat.add_assoc, ← add_succ_right_eq]
        exact htmp
      refine emitWordOpsLExpr_wp rest (widths.size + 1) (widths.push op.outWidth)
        (env.push ⟨op.outWidth, evalWordOp env op⟩) widthsF tmpId k ρ1 J m (by simp) hok1 hwf hle.2
        htmp1 (fun ρ2 hok2 hpres2 => ?_)
      exact hk ρ2 hok2 (fun i hi =>
        (hpres2 i (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi)).trans (hpres1 i hi))
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hopWf)] at hwf
      cases hwf

private theorem pushHVec_size :
    ∀ {ws : List Nat} (hv : BitVecs ws) (acc : Array (Σ w : Nat, BitVec w)),
      (pushHVec hv acc).size = acc.size + ws.length
  | [], (), acc => by simp [pushHVec]
  | _ :: _, (_, xs), acc => by
    dsimp only [pushHVec, List.length_cons]
    rw [pushHVec_size xs, Array.size_push, ← add_succ_right_eq]

private theorem pushHVec_getElem?_lt :
    ∀ {ws : List Nat} (hv : BitVecs ws) (acc : Array (Σ w : Nat, BitVec w)) {i : Nat},
      i < acc.size → (pushHVec hv acc)[i]? = acc[i]?
  | [], (), _, _, _ => rfl
  | _ :: _, (x, xs), acc, _, hi => by
    dsimp only [pushHVec]
    rw [pushHVec_getElem?_lt xs (acc.push ⟨_, x⟩)
        (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi),
      Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]

private theorem pushHVec_lookup_encode :
    ∀ {ws : List Nat} (hv : BitVecs ws) (acc : Array (Σ w : Nat, BitVec w))
      (j : Nat) (hj : j < ws.length),
      (encodeHVec64 hv)[j]'(by rw [encodeHVec64_length]; exact hj) =
        encode64 (lookupBv (pushHVec hv acc) (ws[j]'hj) (acc.size + j))
  | [], (), _, _, hj => nomatch hj
  | w :: ws, (x, xs), acc, j, hj => by
    cases j with
    | zero =>
      simp only [encodeHVec64, List.getElem_cons_zero, pushHVec]
      unfold lookupBv
      rw [Nat.add_zero, pushHVec_getElem?_lt xs (acc.push ⟨w, x⟩) (by simp),
        Array.getElem?_push_size]
      simp
    | succ j' =>
      have hj' : j' < ws.length := Nat.lt_of_succ_lt_succ hj
      simp only [encodeHVec64, List.getElem_cons_succ, pushHVec]
      have ih := pushHVec_lookup_encode xs (acc.push ⟨w, x⟩) j' hj'
      rw [Array.size_push, ← add_succ_right_eq] at ih
      exact ih

private theorem initial_slotEnvOk {In Reg : List Nat} (ins : BitVecs In) (regs : BitVecs Reg)
    (ρ : VEnv)
    (hIn : ∀ j (hj : j < In.length),
      ρ.get (16 + j) i64 =
        some ((encodeHVec64 ins)[j]'(by rw [encodeHVec64_length]; exact hj)))
    (hReg : ∀ j (hj : j < Reg.length),
      ρ.get (16 + (In.length + j)) i64 =
        some ((encodeHVec64 regs)[j]'(by rw [encodeHVec64_length]; exact hj))) :
    SlotEnvOk ρ (pushHVec regs (pushHVec ins #[])) (In ++ Reg).toArray := by
  let env1 := pushHVec ins (#[] : Array (Σ w : Nat, BitVec w))
  let env0 := pushHVec regs env1
  have hsz1 : env1.size = In.length := by dsimp only [env1]; rw [pushHVec_size]; simp
  have hsz0 : env0.size = (In ++ Reg).toArray.size := by
    dsimp only [env0]; rw [pushHVec_size, hsz1]; simp
  refine ⟨hsz0, fun s w hsw _ => ?_⟩
  have hsLt : s < (In ++ Reg).length := by have := checkSlotWidth_lt hsw; simpa using this
  unfold checkSlotWidth at hsw
  rw [List.getElem?_toArray] at hsw
  by_cases hsIn : s < In.length
  · rw [List.getElem?_append_left hsIn, List.getElem?_eq_getElem hsIn] at hsw
    simp only [beq_iff_eq] at hsw; subst hsw
    rw [hIn s hsIn, pushHVec_lookup_encode ins #[] s hsIn]
    congr 2; unfold lookupBv
    rw [show (#[] : Array (Σ w : Nat, BitVec w)).size + s = s from Nat.zero_add s,
      pushHVec_getElem?_lt regs env1 (hsz1.symm ▸ hsIn)]
  · let j := s - In.length
    have hge : In.length ≤ s := Nat.le_of_not_lt hsIn
    have hjLt : j < Reg.length := by
      rw [List.length_append] at hsLt
      exact Nat.sub_lt_left_of_lt_add hge (Nat.add_comm In.length Reg.length ▸ hsLt)
    have hsEq : s = In.length + j := (Nat.add_sub_of_le hge).symm
    rw [List.getElem?_append_right hge, show s - In.length = j from rfl,
      List.getElem?_eq_getElem hjLt] at hsw
    simp only [beq_iff_eq] at hsw; subst hsw
    rw [hsEq, hReg j hjLt, pushHVec_lookup_encode regs env1 j hjLt, hsz1]

private theorem encode64_ite {w : Nat} (c : Bool) (t f : BitVec w) :
    encode64 (if c then t else f) = if c then encode64 t else encode64 f := by
  cases c <;> rfl

private theorem asyncReset_isAsserted_iff {ar : AsyncReset}
    {env : Array (Σ w : Nat, BitVec w)} :
    let bit64 := encode64 (lookupBv env 1 ar.rstSlot)
    let tgt : BitVec 64 := if ar.activeLow then 0#64 else 1#64
    decide (bit64 = tgt) = ar.isAsserted env := by
  dsimp only [AsyncReset.isAsserted]
  let b := lookupBv env 1 ar.rstSlot
  have hbCases : b = 0#1 ∨ b = 1#1 := by
    rcases b with ⟨⟨val, hlt⟩⟩
    match val with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
    | _ + 2 => exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 2 _) hlt) (by decide)
  rcases hbCases with hb | hb <;> cases ar.activeLow <;> simp [b, hb, encode64]

private theorem domMaskHas_bv64_eq (domMaskV : BitVec 64) {domId : Nat} (hdom : domId < 64) :
    let sh := domMaskV >>> ((BitVec.ofNat 64 domId).toNat % 64)
    decide ((sh &&& 1#64) = 1#64) = domMaskHas domMaskV.toNat domId := by
  have hdMod : (BitVec.ofNat 64 domId).toNat % 64 = domId := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hdom (by decide)), Nat.mod_eq_of_lt hdom]
  dsimp only [domMaskHas]; rw [hdMod]
  have htoNat : ((domMaskV >>> domId) &&& 1#64).toNat = (domMaskV.toNat >>> domId) &&& 1 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]; rfl
  by_cases h1 : ((domMaskV.toNat >>> domId) &&& 1) = 1
  · have hbv : (domMaskV >>> domId) &&& 1#64 = 1#64 :=
      BitVec.eq_of_toNat_eq (by rw [htoNat, h1]; rfl)
    simp [h1, hbv]
  · have hbv : (domMaskV >>> domId) &&& 1#64 ≠ 1#64 := fun h => h1 (by rw [← htoNat, h]; rfl)
    have hbeq : (((domMaskV.toNat >>> domId) &&& 1) == 1) = false := beq_false_of_ne h1
    rw [decide_eq_false hbv, hbeq]

private theorem checkSlotsList_argsEval {ρ : VEnv} {env : Array (Σ w : Nat, BitVec w)}
    {widths : Array Nat} (hok : SlotEnvOk ρ env widths) (slots : Array Nat) (tmpId : Nat)
    (htmp : 16 + widths.size ≤ tmpId) :
    ∀ (ws : List Nat) (k : Nat),
      allWidthsLe64 ws = true →
      checkSlotsList widths slots ws k = true →
      ArgsEval64 ρ tmpId (slotArrayLArgs slots ws k) (encodeHVec64 (readHVecBv env slots ws k))
  | [], _, _, _ => trivial
  | w :: ws, k, hle, hchk => by
    simp only [allWidthsLe64, List.all_cons, checkSlotsList, Bool.and_eq_true,
      decide_eq_true_eq] at hle hchk
    obtain ⟨hev, hlt⟩ := slotEnvOk_evalSlot hok hchk.1 hle.1
    exact ⟨hev, fun id _ h => by cases h; exact Nat.lt_of_lt_of_le hlt htmp,
      checkSlotsList_argsEval hok slots tmpId htmp ws (k + 1) hle.2 hchk.2⟩

private theorem checkPortDescsWf_argsEval {ρ : VEnv} {env : Array (Σ w : Nat, BitVec w)}
    {widths : Array Nat} (hok : SlotEnvOk ρ env widths) (ports : Array PortDesc) (tmpId : Nat)
    (htmp : 16 + widths.size ≤ tmpId) :
    ∀ (ws : List Nat) (k : Nat),
      allWidthsLe64 ws = true →
      checkPortDescsWf widths ports ws k = true →
      ArgsEval64 ρ tmpId (outPortLArgs ports ws k) (encodeHVec64 (readPortsBv env ports ws k))
  | [], _, _, _ => trivial
  | w :: ws, k, hle, hchk => by
    simp only [allWidthsLe64, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hle
    unfold checkPortDescsWf at hchk
    cases hp : ports[k]? with
    | none => rw [hp] at hchk; cases hchk
    | some p =>
      rw [hp] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      dsimp only [outPortLArgs, readPortsBv, encodeHVec64]
      rw [hp]
      dsimp only
      obtain ⟨hev, hlt⟩ := slotEnvOk_evalSlot hok hchk.1.2 hle.1
      exact ⟨hev, fun id _ h => by cases h; exact Nat.lt_of_lt_of_le hlt htmp,
        checkPortDescsWf_argsEval hok ports tmpId htmp ws (k + 1) hle.2 hchk.2⟩

private theorem emitAsyncOverride_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {env : Array (Σ w : Nat, BitVec w)} {widths : Array Nat}
    (ar? : Option AsyncReset) (w : Nat) (clkCand : LArg) (candVal : BitVec w)
    (dst : LVar) (tmpId : Nat) (cont : LExpr) (ρ : VEnv) (J : JEnv) (m : Mem 64)
    (hok : SlotEnvOk ρ env widths)
    (hCand : LArg.eval ρ i64 clkCand = some (encode64 candVal))
    (hCandNe : ∀ id ty, clkCand = .var id ty → id ≠ tmpId)
    (hdstTy : dst.ty = i64)
    (hArWf : (match ar? with | none => true | some ar => checkSlotWidth widths ar.rstSlot 1) = true)
    (hk : ∀ ρ',
      ρ'.get dst.id i64 = some (encode64
        (match ar? with
         | none => candVal
         | some ar => if ar.isAsserted env then ar.resetVal w else candVal)) →
      (∀ i < tmpId, i ≠ dst.id → ρ' i = ρ i) →
      LExpr.wp Γ Q X cont ρ' J m) :
    LExpr.wp Γ Q X (emitAsyncOverride ar? w clkCand dst tmpId cont) ρ J m := by
  unfold emitAsyncOverride
  cases ar? with
  | none =>
    refine mkLet1_wp (.copy i64) [clkCand] dst cont ρ J m (encode64 candVal, ())
      (encode64 candVal) hdstTy (by dsimp only [evalArgs]; rw [hCand]) rfl ?_
    exact hk _ (venv_get_set_i64 ρ dst.id _) (fun i _ hne => venv_set_ne ρ hne i64 _)
  | some ar =>
    dsimp only at hArWf
    obtain ⟨hrstEv, _⟩ := slotEnvOk_evalSlot hok hArWf (by decide)
    let rstTgt : BitVec 64 := if ar.activeLow then 0#64 else 1#64
    let bit64 := encode64 (lookupBv env 1 ar.rstSlot)
    let c := decide (bit64 = rstTgt)
    refine mkCmp64_wp .eq (slotLArg ar.rstSlot) (imm64Arg rstTgt)
      (tmpLVar tmpId .bool) _ ρ J m bit64 rstTgt c rfl
      (by dsimp only [evalArgs]; rw [hrstEv, larg_eval_imm_i64]) rfl ?_
    have hCand1 : LArg.eval (ρ.set tmpId .bool c) i64 clkCand = some (encode64 candVal) := by
      cases clkCand with
      | imm _ _ => exact hCand
      | var id ty =>
        have hne := hCandNe id ty rfl
        dsimp only [LArg.eval] at hCand ⊢; rwa [venv_get_set_ne _ hne]
    let outVal := if c then encode64 (ar.resetVal w) else encode64 candVal
    refine mkLet1_wp (.select i64) [tmpLArg tmpId .bool, imm64Arg (encode64 (ar.resetVal w)),
        clkCand] dst cont (ρ.set tmpId .bool c) J m
      (c, encode64 (ar.resetVal w), encode64 candVal, ()) outVal hdstTy
      (by dsimp only [evalArgs]; rw [eval_tmp_set_bool, larg_eval_imm_i64, hCand1]) rfl ?_
    have houtEq : outVal = encode64 (if ar.isAsserted env then ar.resetVal w else candVal) := by
      have hcEq : c = ar.isAsserted env := asyncReset_isAsserted_iff
      dsimp only [outVal]
      rw [hcEq, encode64_ite]
    refine hk _ (by rw [← houtEq]; exact venv_get_set_i64 _ dst.id outVal)
      (fun i hi hne => (venv_set_ne' _ hne).trans (venv_set_ne' _ (Nat.ne_of_lt hi)))

private theorem emitAsyncResetRegs_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {env : Array (Σ w : Nat, BitVec w)} {widths : Array Nat}
    (regDescs : Array RegDesc) (numDomains totalSlots regBaseSlot tmpId : Nat)
    (htot : widths.size = totalSlots)
    (htmp : 16 + 2 * totalSlots ≤ tmpId) :
    ∀ (ws : List Nat) (regs : BitVecs ws) (k : Nat) (cont : LExpr)
      (ρ : VEnv) (J : JEnv) (m : Mem 64),
      regBaseSlot + k + ws.length ≤ totalSlots →
      k + ws.length ≤ totalSlots →
      SlotEnvOk ρ env widths →
      checkRegDescsWf widths numDomains regDescs ws k = true →
      (∀ j (hj : j < ws.length),
        ρ.get (16 + (regBaseSlot + k + j)) i64 =
          some ((encodeHVec64 regs)[j]'(by rw [encodeHVec64_length]; exact hj))) →
      (∀ ρ',
        (∀ i < 16 + totalSlots + k, ρ' i = ρ i) →
        ArgsEval64 ρ' tmpId (nbaLArgs totalSlots ws k)
          (encodeHVec64 (applyAsyncResetsAux regDescs env ws regs k)) →
        LExpr.wp Γ Q X cont ρ' J m) →
      LExpr.wp Γ Q X (emitAsyncResetRegs regDescs totalSlots regBaseSlot ws k tmpId cont) ρ J m
  | [], (), _, cont, ρ, J, m, _, _, _, _, _, hk =>
    hk ρ (fun _ _ => rfl) trivial
  | w :: ws, (cur, rest), k, cont, ρ, J, m, hbd, hkbd, hok, hchk, hcur, hk => by
    unfold checkRegDescsWf at hchk
    cases hrd : regDescs[k]? with
    | none => rw [hrd] at hchk; cases hchk
    | some rd =>
      rw [hrd] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      unfold emitAsyncResetRegs emitAsyncResetReg
      rw [hrd]
      have hcur0 : LArg.eval ρ i64 (slotLArg (regBaseSlot + k)) = some (encode64 cur) := by
        have h0 := hcur 0 (Nat.zero_lt_succ _)
        rw [Nat.add_zero] at h0
        exact larg_eval_var_i64 h0
      have hcurLtTot : regBaseSlot + k < totalSlots :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ ws.length) _) hbd
      have htotLtTmp : 16 + totalSlots ≤ tmpId :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left totalSlots (by decide)) 16) htmp
      have hkLtTot : k < totalSlots :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ ws.length) k) hkbd
      have hbd' : regBaseSlot + (k + 1) + ws.length ≤ totalSlots := by
        rw [List.length_cons, add_succ_right_eq (regBaseSlot + k) ws.length,
          Nat.add_assoc regBaseSlot k 1] at hbd
        exact hbd
      have hkbd' : k + 1 + ws.length ≤ totalSlots := by
        rw [List.length_cons, add_succ_right_eq] at hkbd; exact hkbd
      have hstep : LExpr.wp Γ Q X
          (emitAsyncOverride rd.asyncReset? w (slotLArg (regBaseSlot + k))
            (nbaLVar totalSlots k) tmpId
            (emitAsyncResetRegs regDescs totalSlots regBaseSlot ws (k + 1) tmpId cont)) ρ J m := by
        refine emitAsyncOverride_wp rd.asyncReset? w (slotLArg (regBaseSlot + k)) cur
          (nbaLVar totalSlots k) tmpId _ ρ J m hok hcur0
          (fun id _ h => by
            cases h
            exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hcurLtTot 16) htotLtTmp))
          rfl hchk.1.2 (fun ρ1 hgot1 hpres1 => ?_)
        have hok1 : SlotEnvOk ρ1 env widths :=
          ⟨hok.1, fun s w' hsw hw' => by
            have hsLt : s < totalSlots := htot ▸ checkSlotWidth_lt hsw
            have h16sLt : 16 + s < 16 + totalSlots := Nat.add_lt_add_left hsLt 16
            rw [venv_get_eq_of_eq (hpres1 (16 + s) (Nat.lt_of_lt_of_le h16sLt htotLtTmp)
              (ne_of_lt_add h16sLt))]
            exact hok.2 s w' hsw hw'⟩
        refine emitAsyncResetRegs_wp regDescs numDomains totalSlots regBaseSlot tmpId htot htmp
          ws rest (k + 1) cont ρ1 J m hbd' hkbd' hok1 hchk.2
          (fun j hj => by
            have hidxLt : regBaseSlot + (k + 1) + j < totalSlots :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hbd'
            have h16Lt : 16 + (regBaseSlot + (k + 1) + j) < 16 + totalSlots :=
              Nat.add_lt_add_left hidxLt 16
            rw [venv_get_eq_of_eq (hpres1 (16 + (regBaseSlot + (k + 1) + j))
              (Nat.lt_of_lt_of_le h16Lt htotLtTmp) (ne_of_lt_add h16Lt))]
            have hj1 := hcur (j + 1) (Nat.succ_lt_succ hj)
            simp only [encodeHVec64, List.getElem_cons_succ] at hj1
            rw [← Nat.add_assoc regBaseSlot k 1, ← add_succ_right_eq (regBaseSlot + k) j]
            exact hj1)
          (fun ρ2 hpres2 hargs2 => ?_)
        have h16tkLt : 16 + totalSlots + k < tmpId := by
          have : totalSlots + k < 2 * totalSlots := by
            rw [Nat.two_mul]; exact Nat.add_lt_add_left hkLtTot totalSlots
          exact Nat.lt_of_lt_of_le
            (Nat.add_assoc 16 totalSlots k ▸ Nat.add_lt_add_left this 16) htmp
        refine hk ρ2 (fun i hi => (hpres2 i (Nat.lt_succ_of_lt hi)).trans
            (hpres1 i (Nat.lt_trans hi h16tkLt) (Nat.ne_of_lt hi))) ?_
        dsimp only [nbaLArgs, applyAsyncResetsAux, encodeHVec64]
        rw [hrd]; dsimp only
        refine ⟨?_, fun id _ h => by cases h; exact h16tkLt, hargs2⟩
        apply larg_eval_var_i64
        rw [venv_get_eq_of_eq (hpres2 (16 + totalSlots + k) (Nat.lt_succ_self _))]
        cases har : rd.asyncReset? <;> simpa [har, nbaLVar] using hgot1
      cases rd.asyncReset? <;> exact hstep

private theorem emitDomainNextReg_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {env : Array (Σ w : Nat, BitVec w)} {widths : Array Nat}
    (domains : Array ClockDomain) (regDescs : Array RegDesc)
    (domMaskV : BitVec 64) (totalSlots regBaseSlot k w tmpId : Nat)
    (cont : LExpr) (ρ : VEnv) (J : JEnv) (m : Mem 64) (cur : BitVec w)
    (htot : widths.size = totalSlots)
    (htmp : 16 + 2 * totalSlots ≤ tmpId)
    (hdomSz : domains.size ≤ 64)
    (hwLe : w ≤ 64)
    (hrb : regBaseSlot + k < totalSlots)
    (hkLt : k < totalSlots)
    (hok : SlotEnvOk ρ env widths)
    (hdomWf : checkDomainsWf widths domains = true)
    (hmask : ρ.get 3 i64 = some domMaskV)
    (hcur : ρ.get (16 + (regBaseSlot + k)) i64 = some (encode64 cur))
    (rd : RegDesc) (hrd : regDescs[k]? = some rd)
    (hdomLt : rd.domainId < domains.size)
    (hnxtWf : checkSlotWidth widths rd.nextSlot w = true)
    (harWf :
      (match rd.asyncReset? with | none => true | some ar => checkSlotWidth widths ar.rstSlot 1) =
        true)
    (hk : ∀ ρ',
      ρ'.get (16 + totalSlots + k) i64 = some (encode64
        (match rd.asyncReset? with
         | some ar =>
           if ar.isAsserted env then ar.resetVal w
           else if domMaskHas domMaskV.toNat rd.domainId &&
               domainIcgEnabled domains env rd.domainId then
             lookupBv env w rd.nextSlot
           else cur
         | none =>
           if domMaskHas domMaskV.toNat rd.domainId &&
               domainIcgEnabled domains env rd.domainId then
             lookupBv env w rd.nextSlot
           else cur)) →
      (∀ i < 16 + totalSlots + k, ρ' i = ρ i) →
      LExpr.wp Γ Q X cont ρ' J m) :
    LExpr.wp Γ Q X (emitDomainNextReg domains regDescs (paramLArg 3)
      totalSlots regBaseSlot k w tmpId cont) ρ J m := by
  unfold emitDomainNextReg
  rw [hrd]; dsimp only
  have hdomSome : ∃ dom, domains[rd.domainId]? = some dom ∧
      (match dom.icgEnSlot? with | none => true | some s => checkSlotWidth widths s 1) = true := by
    unfold checkDomainsWf at hdomWf
    rw [List.all_eq_true] at hdomWf
    have hi := hdomWf rd.domainId (List.mem_range.mpr hdomLt)
    cases hd : domains[rd.domainId]? with
    | none => rw [hd] at hi; cases hi
    | some dom =>
      rw [hd, Bool.and_eq_true] at hi
      exact ⟨dom, rfl, hi.2⟩
  obtain ⟨dom, hdomEq, hicgWf⟩ := hdomSome
  rw [hdomEq]; dsimp only
  have hdom64 : rd.domainId < 64 := Nat.lt_of_lt_of_le hdomLt hdomSz
  rw [ite_eq_left_iff.mpr (fun h => absurd hdom64 h)]
  let dBv := BitVec.ofNat 64 rd.domainId
  let sh := domMaskV >>> (dBv.toNat % 64)
  let bit := sh &&& 1#64
  let domEn := decide (bit = 1#64)
  have hdomEnEq : domEn = domMaskHas domMaskV.toNat rd.domainId :=
    domMaskHas_bv64_eq domMaskV hdom64
  refine mkLet1_wp (.lshr i64) [paramLArg 3, imm64Arg dBv] (tmpLVar tmpId i64) _ ρ J m
    (domMaskV, dBv, ()) sh rfl
    (by dsimp only [evalArgs, paramLArg]; rw [larg_eval_var_i64 hmask, larg_eval_imm_i64]) rfl ?_
  refine mkLet1_wp (.and i64) [tmpLArg tmpId i64, imm64Arg 1#64] (tmpLVar (tmpId + 1) i64) _
    (ρ.set tmpId i64 sh) J m (sh, 1#64, ()) bit rfl
    (by dsimp only [evalArgs]; rw [eval_tmp_set_i64, larg_eval_imm_i64]) rfl ?_
  refine mkCmp64_wp .eq (tmpLArg (tmpId + 1) i64) (imm64Arg 1#64)
    (tmpLVar (tmpId + 2) .bool) _ ((ρ.set tmpId i64 sh).set (tmpId + 1) i64 bit) J m
    bit 1#64 domEn rfl
    (by dsimp only [evalArgs]; rw [eval_tmp_set_i64, larg_eval_imm_i64]) rfl ?_
  let ρ3 := ((ρ.set tmpId i64 sh).set (tmpId + 1) i64 bit).set (tmpId + 2) .bool domEn
  have hpres3 : ∀ i < tmpId, ρ3 i = ρ i := fun i hi =>
    (venv_set_ne' _ (ne_of_lt_add hi)).trans
      ((venv_set_ne' _ (ne_of_lt_add hi)).trans (venv_set_ne' _ (Nat.ne_of_lt hi)))
  have htotLtTmp : 16 + totalSlots ≤ tmpId :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left totalSlots (by decide)) 16) htmp
  have h16tkLt : 16 + totalSlots + k < tmpId := by
    have : totalSlots + k < 2 * totalSlots := by
      rw [Nat.two_mul]; exact Nat.add_lt_add_left hkLt totalSlots
    exact Nat.lt_of_lt_of_le (Nat.add_assoc 16 totalSlots k ▸ Nat.add_lt_add_left this 16) htmp
  have hok3 : SlotEnvOk ρ3 env widths :=
    ⟨hok.1, fun s w' hsw hw' => by
      have hsLt : s < totalSlots := htot ▸ checkSlotWidth_lt hsw
      rw [venv_get_eq_of_eq (hpres3 (16 + s)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsLt 16) htotLtTmp))]
      exact hok.2 s w' hsw hw'⟩
  obtain ⟨hnxtEv3, _⟩ := slotEnvOk_evalSlot hok3 hnxtWf hwLe
  have hcurEv3 : LArg.eval ρ3 i64 (slotLArg (regBaseSlot + k)) = some (encode64 cur) := by
    apply larg_eval_var_i64
    rw [venv_get_eq_of_eq (hpres3 (16 + (regBaseSlot + k))
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrb 16) htotLtTmp))]
    exact hcur
  let nxtVal := lookupBv env w rd.nextSlot
  let clkCandVal :=
    if domMaskHas domMaskV.toNat rd.domainId && domainIcgEnabled domains env rd.domainId then
      nxtVal
    else cur
  have hTargetEq :
      (match rd.asyncReset? with
       | none => clkCandVal
       | some ar => if ar.isAsserted env then ar.resetVal w else clkCandVal) =
      (match rd.asyncReset? with
       | some ar => if ar.isAsserted env then ar.resetVal w else clkCandVal
       | none => clkCandVal) := by cases rd.asyncReset? <;> rfl
  cases hicg : dom.icgEnSlot? with
  | none =>
    have hicgEn : domainIcgEnabled domains env rd.domainId = true := by
      unfold domainIcgEnabled; rw [hdomEq]; dsimp only; rw [hicg]
    have hcandEq : (if domEn then encode64 nxtVal else encode64 cur) = encode64 clkCandVal := by
      rw [hdomEnEq]; dsimp only [clkCandVal]; rw [hicgEn, Bool.and_true, encode64_ite]
    refine mkLet1_wp (.select i64)
      [tmpLArg (tmpId + 2) .bool, slotLArg rd.nextSlot, slotLArg (regBaseSlot + k)]
      (tmpLVar (tmpId + 3) i64) _ ρ3 J m (domEn, encode64 nxtVal, encode64 cur, ())
      (encode64 clkCandVal) rfl
      (by dsimp only [evalArgs, ρ3]; rw [eval_tmp_set_bool, hnxtEv3, hcurEv3])
      (by dsimp only [OpCode.wp]; rw [hcandEq]) ?_
    let ρ4 := ρ3.set (tmpId + 3) i64 (encode64 clkCandVal)
    have hok4 : SlotEnvOk ρ4 env widths :=
      ⟨hok3.1, fun s w' hsw hw' => by
        have hsLt : s < totalSlots := htot ▸ checkSlotWidth_lt hsw
        dsimp only [ρ4]
        rw [venv_get_set_ne _ (ne_of_lt_add
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsLt 16) htotLtTmp))]
        exact hok3.2 s w' hsw hw'⟩
    refine emitAsyncOverride_wp rd.asyncReset? w (tmpLArg (tmpId + 3) i64) clkCandVal
      (nbaLVar totalSlots k) (tmpId + 4) cont ρ4 J m hok4
      (eval_tmp_set_i64 ρ3 (tmpId + 3) _)
      (fun id _ h => by cases h; exact Nat.ne_of_lt (Nat.lt_succ_self (tmpId + 3)))
      rfl harWf (fun ρ5 hgot5 hpres5 => ?_)
    rw [hTargetEq] at hgot5
    refine hk ρ5 hgot5 (fun i hi => ?_)
    have hiTmp : i < tmpId := Nat.lt_trans hi h16tkLt
    rw [hpres5 i (lt_add_of_lt hiTmp) (Nat.ne_of_lt hi)]
    exact (venv_set_ne ρ3 (ne_of_lt_add hiTmp) i64 _).trans (hpres3 i hiTmp)
  | some icgSlot =>
    rw [hicg] at hicgWf
    obtain ⟨hicgEv3, _⟩ := slotEnvOk_evalSlot hok3 hicgWf (by decide)
    let icgBit64 := encode64 (lookupBv env 1 icgSlot)
    let icgAct := decide (icgBit64 = 1#64)
    have hicgActEq : icgAct = domainIcgEnabled domains env rd.domainId := by
      unfold domainIcgEnabled; rw [hdomEq]; dsimp only; rw [hicg]
      let b := lookupBv env 1 icgSlot
      have hbCases : b = 0#1 ∨ b = 1#1 := by
        rcases b with ⟨⟨val, hlt⟩⟩
        match val with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr rfl
        | _ + 2 => exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 2 _) hlt) (by decide)
      rcases hbCases with hb | hb <;> simp [icgAct, icgBit64, b, hb, encode64]
    refine mkCmp64_wp .eq (slotLArg icgSlot) (imm64Arg 1#64)
      (tmpLVar (tmpId + 3) .bool) _ ρ3 J m icgBit64 1#64 icgAct rfl
      (by dsimp only [evalArgs]; rw [hicgEv3, larg_eval_imm_i64]) rfl ?_
    let ρ4 := ρ3.set (tmpId + 3) .bool icgAct
    have hdomEn4 : LArg.eval ρ4 .bool (tmpLArg (tmpId + 2) .bool) = some domEn := by
      apply eval_tmp_bool; dsimp only [ρ4, ρ3]
      rw [venv_get_set_ne _ (Nat.ne_of_lt (Nat.lt_succ_self (tmpId + 2)))]
      exact venv_get_set_bool _ (tmpId + 2) domEn
    let effEn := domEn && icgAct
    refine mkLet1_wp (.and .bool) [tmpLArg (tmpId + 2) .bool, tmpLArg (tmpId + 3) .bool]
      (tmpLVar (tmpId + 4) .bool) _ ρ4 J m (domEn, icgAct, ()) effEn rfl
      (by dsimp only [evalArgs, ρ4]; rw [hdomEn4, eval_tmp_set_bool]) rfl ?_
    let ρ5 := ρ4.set (tmpId + 4) .bool effEn
    have hnxtEv5 : LArg.eval ρ5 i64 (slotLArg rd.nextSlot) = some (encode64 nxtVal) := by
      have hsLt : rd.nextSlot < totalSlots := htot ▸ checkSlotWidth_lt hnxtWf
      have h16Lt : 16 + rd.nextSlot < tmpId :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsLt 16) htotLtTmp
      exact eval_slot_set_ne (eval_slot_set_ne hnxtEv3 (ne_of_lt_add h16Lt)) (ne_of_lt_add h16Lt)
    have hcurEv5 : LArg.eval ρ5 i64 (slotLArg (regBaseSlot + k)) = some (encode64 cur) := by
      have h16Lt : 16 + (regBaseSlot + k) < tmpId :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrb 16) htotLtTmp
      exact eval_slot_set_ne (eval_slot_set_ne hcurEv3 (ne_of_lt_add h16Lt)) (ne_of_lt_add h16Lt)
    have hcandEq : (if effEn then encode64 nxtVal else encode64 cur) = encode64 clkCandVal := by
      have hEffEq : effEn = (domMaskHas domMaskV.toNat rd.domainId &&
          domainIcgEnabled domains env rd.domainId) := by
        dsimp only [effEn]; rw [hdomEnEq, hicgActEq]
      rw [hEffEq]; dsimp only [clkCandVal]; rw [encode64_ite]
    refine mkLet1_wp (.select i64)
      [tmpLArg (tmpId + 4) .bool, slotLArg rd.nextSlot, slotLArg (regBaseSlot + k)]
      (tmpLVar (tmpId + 5) i64) _ ρ5 J m (effEn, encode64 nxtVal, encode64 cur, ())
      (encode64 clkCandVal) rfl
      (by dsimp only [evalArgs, ρ5]; rw [eval_tmp_set_bool, hnxtEv5, hcurEv5])
      (by dsimp only [OpCode.wp]; rw [hcandEq]) ?_
    let ρ6 := ρ5.set (tmpId + 5) i64 (encode64 clkCandVal)
    have hok6 : SlotEnvOk ρ6 env widths :=
      ⟨hok3.1, fun s w' hsw hw' => by
        have hsLt : s < totalSlots := htot ▸ checkSlotWidth_lt hsw
        have h16Lt : 16 + s < tmpId :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsLt 16) htotLtTmp
        dsimp only [ρ6, ρ5, ρ4]
        rw [venv_get_set_ne _ (ne_of_lt_add h16Lt), venv_get_set_ne _ (ne_of_lt_add h16Lt),
          venv_get_set_ne _ (ne_of_lt_add h16Lt)]
        exact hok3.2 s w' hsw hw'⟩
    refine emitAsyncOverride_wp rd.asyncReset? w (tmpLArg (tmpId + 5) i64) clkCandVal
      (nbaLVar totalSlots k) (tmpId + 6) cont ρ6 J m hok6
      (eval_tmp_set_i64 ρ5 (tmpId + 5) _)
      (fun id _ h => by cases h; exact Nat.ne_of_lt (Nat.lt_succ_self (tmpId + 5)))
      rfl harWf (fun ρ7 hgot7 hpres7 => ?_)
    rw [hTargetEq] at hgot7
    refine hk ρ7 hgot7 (fun i hi => ?_)
    have hiTmp : i < tmpId := Nat.lt_trans hi h16tkLt
    rw [hpres7 i (lt_add_of_lt hiTmp) (Nat.ne_of_lt hi)]
    refine Eq.trans ?_ (hpres3 i hiTmp)
    dsimp only [ρ6, ρ5, ρ4]
    rw [venv_set_ne _ (ne_of_lt_add hiTmp), venv_set_ne _ (ne_of_lt_add hiTmp),
      venv_set_ne _ (ne_of_lt_add hiTmp)]

private theorem emitDomainNextRegs_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {env : Array (Σ w : Nat, BitVec w)} {widths : Array Nat}
    (domains : Array ClockDomain) (regDescs : Array RegDesc)
    (domMaskV : BitVec 64) (totalSlots regBaseSlot tmpId : Nat)
    (htot : widths.size = totalSlots)
    (htmp : 16 + 2 * totalSlots ≤ tmpId)
    (hdomSz : domains.size ≤ 64)
    (hdomWf : checkDomainsWf widths domains = true) :
    ∀ (ws : List Nat) (regs : BitVecs ws) (k : Nat) (cont : LExpr)
      (ρ : VEnv) (J : JEnv) (m : Mem 64),
      allWidthsLe64 ws = true →
      regBaseSlot + k + ws.length ≤ totalSlots →
      k + ws.length ≤ totalSlots →
      SlotEnvOk ρ env widths →
      ρ.get 3 i64 = some domMaskV →
      checkRegDescsWf widths domains.size regDescs ws k = true →
      (∀ j (hj : j < ws.length),
        ρ.get (16 + (regBaseSlot + k + j)) i64 =
          some ((encodeHVec64 regs)[j]'(by rw [encodeHVec64_length]; exact hj))) →
      (∀ ρ',
        (∀ i < 16 + totalSlots + k, ρ' i = ρ i) →
        ArgsEval64 ρ' tmpId (nbaLArgs totalSlots ws k)
          (encodeHVec64 (evalDomainNextAux domains regDescs env domMaskV.toNat ws regs k)) →
        LExpr.wp Γ Q X cont ρ' J m) →
      LExpr.wp Γ Q X
        (emitDomainNextRegs domains regDescs (paramLArg 3) totalSlots regBaseSlot ws k tmpId cont)
        ρ J m
  | [], (), _, cont, ρ, J, m, _, _, _, _, _, _, _, hk =>
    hk ρ (fun _ _ => rfl) trivial
  | w :: ws, (cur, rest), k, cont, ρ, J, m, hwLe, hbd, hkbd, hok, hmask, hchk, hcur, hk => by
    simp only [allWidthsLe64, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hwLe
    unfold checkRegDescsWf at hchk
    cases hrd : regDescs[k]? with
    | none => rw [hrd] at hchk; cases hchk
    | some rd =>
      rw [hrd] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      have hcur0 : ρ.get (16 + (regBaseSlot + k)) i64 = some (encode64 cur) := by
        have h0 := hcur 0 (Nat.zero_lt_succ _)
        rwa [Nat.add_zero] at h0
      have hrbLt : regBaseSlot + k < totalSlots :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ ws.length) _) hbd
      have hkLtTot : k < totalSlots :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ ws.length) k) hkbd
      have hbd' : regBaseSlot + (k + 1) + ws.length ≤ totalSlots := by
        rw [List.length_cons, add_succ_right_eq (regBaseSlot + k) ws.length,
          Nat.add_assoc regBaseSlot k 1] at hbd
        exact hbd
      have hkbd' : k + 1 + ws.length ≤ totalSlots := by
        rw [List.length_cons, add_succ_right_eq] at hkbd; exact hkbd
      unfold emitDomainNextRegs
      refine emitDomainNextReg_wp domains regDescs domMaskV totalSlots regBaseSlot k w tmpId
        _ ρ J m cur htot htmp hdomSz hwLe.1 hrbLt hkLtTot hok hdomWf hmask hcur0 rd hrd
        hchk.1.1.1.2 hchk.1.1.2 hchk.1.2 (fun ρ1 hgot1 hpres1 => ?_)
      have hok1 : SlotEnvOk ρ1 env widths :=
        ⟨hok.1, fun s w' hsw hw' => by
          have hsLt : s < totalSlots := htot ▸ checkSlotWidth_lt hsw
          rw [venv_get_eq_of_eq (hpres1 (16 + s) (lt_add_of_lt (Nat.add_lt_add_left hsLt 16)))]
          exact hok.2 s w' hsw hw'⟩
      have h3Lt : 3 < 16 + totalSlots + k :=
        lt_add_of_lt (lt_add_of_lt (by decide : 3 < 16))
      refine emitDomainNextRegs_wp domains regDescs domMaskV totalSlots regBaseSlot tmpId
        htot htmp hdomSz hdomWf ws rest (k + 1) cont ρ1 J m hwLe.2 hbd' hkbd' hok1
        (by rw [venv_get_eq_of_eq (hpres1 3 h3Lt)]; exact hmask) hchk.2
        (fun j hj => by
          have hidxLt : regBaseSlot + (k + 1) + j < totalSlots :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hbd'
          rw [venv_get_eq_of_eq (hpres1 (16 + (regBaseSlot + (k + 1) + j))
            (lt_add_of_lt (Nat.add_lt_add_left hidxLt 16)))]
          have hj1 := hcur (j + 1) (Nat.succ_lt_succ hj)
          simp only [encodeHVec64, List.getElem_cons_succ] at hj1
          rw [← Nat.add_assoc regBaseSlot k 1, ← add_succ_right_eq (regBaseSlot + k) j]
          exact hj1)
        (fun ρ2 hpres2 hargs2 => ?_)
      have h16tkLt : 16 + totalSlots + k < tmpId := by
        have : totalSlots + k < 2 * totalSlots := by
          rw [Nat.two_mul]; exact Nat.add_lt_add_left hkLtTot totalSlots
        exact Nat.lt_of_lt_of_le (Nat.add_assoc 16 totalSlots k ▸ Nat.add_lt_add_left this 16) htmp
      refine hk ρ2 (fun i hi => (hpres2 i (Nat.lt_succ_of_lt hi)).trans (hpres1 i hi)) ?_
      dsimp only [nbaLArgs, evalDomainNextAux, encodeHVec64]
      rw [hrd]; dsimp only
      refine ⟨?_, fun id _ h => by cases h; exact h16tkLt, hargs2⟩
      apply larg_eval_var_i64
      rw [venv_get_eq_of_eq (hpres2 (16 + totalSlots + k) (Nat.lt_succ_self _))]
      exact hgot1

/-! ## 4. Top-Level `Func.wp` Refinement Theorems (`<= std3`, `0 sorry`) -/

private theorem checkWordOpsWf_size :
    ∀ (ops : List WordOp) (base widthsF : Array Nat),
      checkWordOpsWf base ops = some widthsF →
      widthsF.size = base.size + ops.length
  | [], base, widthsF, h => by
    simp only [checkWordOpsWf, Option.some.injEq] at h
    subst h; simp
  | op :: rest, base, widthsF, h => by
    unfold checkWordOpsWf at h
    split at h
    · rw [checkWordOpsWf_size rest (base.push op.outWidth) widthsF h, Array.size_push,
        List.length_cons, ← add_succ_right_eq]
    · cases h

private theorem finishSimLFn_func_wp {name : Sym} {params : List LVar} {body : LExpr}
    {tf : LeanQbe.T.TFlatFn} {SpecOf : Spec (params.map (·.ty)) [i64]}
    (h : finishSimLFn name params body = .ok tf)
    (Γ : Env)
    (hwp : ∀ (xs : Tup Val (params.map (·.ty))) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      SpecOf xs m Q X →
      LExpr.wp Γ Q X body (VEnv.empty.bind params (params.map (·.ty)) xs) JEnv.empty m) :
    ∃ (has : tf.toFn.as = params.map (·.ty)) (hrs : tf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tf.toFn.as) (m : Mem 64) (Q : Post tf.toFn.rs) (X : XPost),
        SpecOf (has ▸ xs) m (hrs ▸ Q) X →
        Func.wp Γ tf.toFn.body xs m Q X := by
  dsimp only [finishSimLFn] at h
  cases he : lExprToTFlat (({} : LFlatCtx).pushVars params) [i64] body with
  | error _ => simp [he, Bind.bind, Except.bind] at h
  | ok rawTf =>
    simp only [he, Bind.bind, Except.bind] at h
    split at h
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, rfl, fun xs m Q X hs => lExprToTFlat_func_sound he Γ xs m Q X (hwp xs m Q X hs)⟩
    · cases h

private theorem loadInRegAndEvalOps_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {In Reg : List Nat} {ins : BitVecs In} {regs : BitVecs Reg}
    {stmts : Array WordOp} {widthsF : Array Nat} {Rrest : Mem 64 → Prop}
    {pIn pSt : BitVec 64} {ρ0 : VEnv} {m : Mem 64} {k : LExpr}
    (hm : (array64 pIn (encodeHVec64 ins) ⋆ array64 pSt (encodeHVec64 regs) ⋆ Rrest) m)
    (hp0 : ρ0.get 0 i64 = some pIn) (hp1 : ρ0.get 1 i64 = some pSt)
    (hopsWf : checkWordOpsWf (In ++ Reg).toArray stmts.toList = some widthsF)
    (hOpsLe : stmts.toList.all checkWordOpLe64 = true)
    (hk : ∀ ρ3,
      SlotEnvOk ρ3 (evalWordOps (pushHVec regs (pushHVec ins #[])) stmts.toList) widthsF →
      (∀ i < 16, ρ3 i = ρ0 i) →
      (∀ j (hj : j < Reg.length),
        ρ3.get (16 + (In.length + 0 + j)) i64 =
          some ((encodeHVec64 regs)[j]'(by rw [encodeHVec64_length]; exact hj))) →
      LExpr.wp Γ Q X k ρ3 JEnv.empty m) :
    let totalSlots := In.length + Reg.length + stmts.size
    let t0 := tmpBaseOf totalSlots
    LExpr.wp Γ Q X
      (emitLoadSlots (paramLArg 0) 0 0 In.length t0
        (emitLoadSlots (paramLArg 1) In.length 0 Reg.length t0
          (emitWordOpsLExpr (In.length + Reg.length) stmts.toList t0 k)))
      ρ0 JEnv.empty m := by
  intro totalSlots t0
  have hInLeTot : In.length ≤ totalSlots :=
    Nat.le_trans (Nat.le_add_right In.length Reg.length) (Nat.le_add_right _ stmts.size)
  have hInRegLeTot : In.length + Reg.length ≤ totalSlots := Nat.le_add_right _ stmts.size
  have hmIn : (array64 pIn (encodeHVec64 ins) ⋆ (array64 pSt (encodeHVec64 regs) ⋆ Rrest)) m :=
    fperm% hm
  refine emitLoadSlots_wp 0 hmIn (by decide) 0 In.length t0 ρ0 JEnv.empty _
    (by rw [encodeHVec64_length, Nat.zero_add])
    (by rw [encodeHVec64_length, Nat.add_zero]; exact add16_le_tmpBase hInLeTot) hp0
    (fun ρ1 hpres1 hgotIn1 => ?_)
  have hmSt : (array64 pSt (encodeHVec64 regs) ⋆ (array64 pIn (encodeHVec64 ins) ⋆ Rrest)) m :=
    fperm% hm
  have h1Pres : ρ1 1 = ρ0 1 :=
    hpres1 1 (lt_tmpBase_of_lt16 (by decide)) (Or.inl (by decide))
  refine emitLoadSlots_wp In.length hmSt (by decide) 0 Reg.length t0 ρ1 JEnv.empty _
    (by rw [encodeHVec64_length, Nat.zero_add])
    (by rw [encodeHVec64_length, Nat.add_assoc]; exact add16_le_tmpBase hInRegLeTot)
    (by rw [venv_get_eq_of_eq h1Pres]; exact hp1)
    (fun ρ2 hpres2 hgotReg2 => ?_)
  have hSlot0 : SlotEnvOk ρ2 (pushHVec regs (pushHVec ins #[])) (In ++ Reg).toArray := by
    refine initial_slotEnvOk ins regs ρ2 (fun j hj => ?_) (fun j hj => ?_)
    · have h16jLt : 16 + j < 16 + In.length + 0 := by
        rw [Nat.add_zero]; exact Nat.add_lt_add_left hj 16
      have h16jTmp : 16 + j < t0 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj hInLeTot) 16)
          (add16_le_tmpBase (Nat.le_refl totalSlots))
      rw [venv_get_eq_of_eq (hpres2 (16 + j) h16jTmp (Or.inl h16jLt))]
      simpa using hgotIn1 j hj
    · simpa using hgotReg2 j hj
  have htmpOps : 16 + (In ++ Reg).toArray.size + stmts.toList.length < t0 := by
    rw [List.size_toArray, List.length_append, Array.length_toList, Nat.add_assoc]
    exact add16_lt_tmpBase (Nat.le_refl totalSlots)
  refine emitWordOpsLExpr_wp stmts.toList (In.length + Reg.length) (In ++ Reg).toArray
    (pushHVec regs (pushHVec ins #[])) widthsF t0 _ ρ2 JEnv.empty m
    (by simp) hSlot0 hopsWf hOpsLe htmpOps (fun ρ3 hSlot3 hpres3 => ?_)
  refine hk ρ3 hSlot3 (fun i hi => ?_) (fun j hj => ?_)
  · have hiTmp : i < t0 := lt_tmpBase_of_lt16 hi
    have hiOps : i < 16 + (In ++ Reg).toArray.size := lt_add_of_lt hi
    have hiIn : i < 16 + 0 + 0 := hi
    have hiReg : i < 16 + In.length + 0 := lt_add_of_lt (lt_add_of_lt hi)
    exact (hpres3 i hiOps).trans ((hpres2 i hiTmp (Or.inl hiReg)).trans
      (hpres1 i hiTmp (Or.inl hiIn)))
  · have hlt : 16 + (In.length + 0 + j) < 16 + (In ++ Reg).toArray.size := by
      rw [List.size_toArray, List.length_append, Nat.add_zero]
      exact Nat.add_lt_add_left (Nat.add_lt_add_left hj In.length) 16
    rw [venv_get_eq_of_eq (hpres3 _ hlt)]
    simpa using hgotReg2 j hj

/-- **Phase 3 Main Single-Step Compiler Soundness (`<= std3`):**
Every `WordModule` passing `checkWordModuleLe64` and lowered via `compileWordStep` satisfies
`wordStepSpec wm` (refining `WordModule.step` bit-for-bit across all inputs, registers, and
outputs over any caller memory frame `R`). -/
theorem simStep_wp_refines_wordModule {In Reg Out : List Nat}
    {name : Sym} {wm : WordModule In Reg Out} {tf : LeanQbe.T.TFlatFn}
    (hchk : checkWordModuleLe64 wm = true)
    (hcomp : compileWordStep name wm = .ok tf) (Γ : Env) :
    ∃ (has : tf.toFn.as = [i64, i64, i64, i64]) (hrs : tf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tf.toFn.as) (m : Mem 64) (Q : Post tf.toFn.rs) (X : XPost),
        wordStepSpec wm (has ▸ xs) m (hrs ▸ Q) X →
        Func.wp Γ tf.toFn.body xs m Q X := by
  refine finishSimLFn_func_wp (SpecOf := wordStepSpec wm) hcomp Γ ?_
  rintro ⟨pIn, pSt, pOut, pTmp, ⟨⟩⟩ m Q X
    ⟨ins, regs, out0, tmpWords, R, houtLen, hm, hQ⟩
  simp only [checkWordModuleLe64, WordModule.checkWf, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, hrestWf⟩, _⟩, hRegLe⟩, hOutLe⟩, hOpsLe⟩
  cases hopsWf : checkWordOpsWf (In ++ Reg).toArray wm.stmts.toList with
  | none => rw [hopsWf] at hrestWf; cases hrestWf
  | some widthsF =>
    rw [hopsWf] at hrestWf
    simp only [Bool.and_eq_true] at hrestWf
    rcases hrestWf with ⟨⟨⟨_, hNextSlots⟩, hOutSlots⟩, _⟩
    have hSzF : widthsF.size = In.length + Reg.length + wm.stmts.size := by
      have := checkWordOpsWf_size wm.stmts.toList (In ++ Reg).toArray widthsF hopsWf
      simpa [List.size_toArray, List.length_append, Array.length_toList, Nat.add_assoc] using this
    let totalSlots := In.length + Reg.length + wm.stmts.size
    let t0 := tmpBaseOf totalSlots
    have hSzLeT0 : 16 + widthsF.size ≤ t0 := hSzF ▸ add16_le_tmpBase (Nat.le_refl totalSlots)
    unfold wordStepLExpr
    dsimp only [SimArenaMem] at hm
    refine loadInRegAndEvalOps_wp
      (Rrest := array64 pOut out0 ⋆ array64 pTmp tmpWords ⋆ R)
      (fperm% hm) rfl rfl hopsWf hOpsLe (fun ρ3 hSlot3 hpres3 _ => ?_)
    have hp1_3 : ρ3.get 1 i64 = some pSt := by
      rw [venv_get_eq_of_eq (hpres3 1 (by decide))]; rfl
    have hp2_3 : ρ3.get 2 i64 = some pOut := by
      rw [venv_get_eq_of_eq (hpres3 2 (by decide))]; rfl
    have hOutArgs := checkSlotsList_argsEval hSlot3 wm.outSlots t0 hSzLeT0 Out 0 hOutLe hOutSlots
    have hmOut : (array64 pOut out0 ⋆
        (array64 pIn (encodeHVec64 ins) ⋆ array64 pSt (encodeHVec64 regs) ⋆
          array64 pTmp tmpWords ⋆ R)) m := fperm% hm
    refine emitStoreArgs_wp (by decide) (slotArrayLArgs wm.outSlots Out 0)
      (encodeHVec64 (readHVecBv (wm.evalEnv ins regs) wm.outSlots Out 0)) out0 t0
      ρ3 JEnv.empty _ m _ (le16_tmpBase totalSlots) hp2_3 hOutArgs
      (by rw [houtLen, encodeHVec64_length]) hmOut (fun ρ4 m1 hpres4 hm1 => ?_)
    have hSlot4 : SlotEnvOk ρ4 (wm.evalEnv ins regs) widthsF :=
      ⟨hSlot3.1, fun s w hsw hw => by
        have hsLt := checkSlotWidth_lt hsw
        rw [venv_get_eq_of_eq (hpres4 (16 + s)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsLt 16) hSzLeT0))]
        exact hSlot3.2 s w hsw hw⟩
    have hp1_4 : ρ4.get 1 i64 = some pSt := by
      rw [venv_get_eq_of_eq (hpres4 1 (lt_tmpBase_of_lt16 (by decide)))]; exact hp1_3
    have hNextArgs :=
      checkSlotsList_argsEval hSlot4 wm.nextRegSlots t0 hSzLeT0 Reg 0 hRegLe hNextSlots
    have hm1St : (array64 pSt (encodeHVec64 regs) ⋆
        (array64 pIn (encodeHVec64 ins) ⋆
          array64 pOut (encodeHVec64 (readHVecBv (wm.evalEnv ins regs) wm.outSlots Out 0)) ⋆
          array64 pTmp tmpWords ⋆ R)) m1 := fperm% hm1
    refine emitStoreArgs_wp (by decide) (slotArrayLArgs wm.nextRegSlots Reg 0)
      (encodeHVec64 (readHVecBv (wm.evalEnv ins regs) wm.nextRegSlots Reg 0))
      (encodeHVec64 regs) t0 ρ4 JEnv.empty _ m1 _ (le16_tmpBase totalSlots)
      hp1_4 hNextArgs (by rw [encodeHVec64_length, encodeHVec64_length]) hm1St
      (fun _ m2 _ hm2 => ?_)
    refine ⟨rfl, (1#64, ()), rfl, hQ m2 ?_⟩
    dsimp only [SimArenaMem, WordModule.step]
    fperm hm2

/-- **Phase 4 Clockless Combinational Soundness (`qz_eval_comb`, `<= std3`):**
`compileSimEvalComb` refines `SimModule.evalComb`, updating primary outputs immediately with
zero register mutation (certifying T2 clockless tri-state paths such as `safe_kill` / `uio_oe`). -/
theorem evalComb_wp_refines_simModule {In Reg Out : List Nat}
    {name : Sym} {sm : SimModule In Reg Out} {tf : LeanQbe.T.TFlatFn}
    (hchk : checkSimModuleLe64 sm = true)
    (hcomp : compileSimEvalComb name sm = .ok tf) (Γ : Env) :
    ∃ (has : tf.toFn.as = [i64, i64, i64]) (hrs : tf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tf.toFn.as) (m : Mem 64) (Q : Post tf.toFn.rs) (X : XPost),
        simEvalCombSpec sm (has ▸ xs) m (hrs ▸ Q) X →
        Func.wp Γ tf.toFn.body xs m Q X := by
  refine finishSimLFn_func_wp (SpecOf := simEvalCombSpec sm) hcomp Γ ?_
  rintro ⟨pIn, pSt, pOut, ⟨⟩⟩ m Q X ⟨ins, regs, out0, R, houtLen, hm, hQ⟩
  simp only [checkSimModuleLe64, SimModule.checkWf, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨_, hrestWf⟩, _⟩, _⟩, _⟩, _⟩, hOutLe⟩, hOpsLe⟩
  cases hopsWf : checkWordOpsWf (In ++ Reg).toArray sm.stmts.toList with
  | none => rw [hopsWf] at hrestWf; cases hrestWf
  | some widthsF =>
    rw [hopsWf] at hrestWf
    simp only [Bool.and_eq_true] at hrestWf
    rcases hrestWf with ⟨⟨⟨_, hOutPorts⟩, _⟩, _⟩
    have hSzF : widthsF.size = In.length + Reg.length + sm.stmts.size := by
      have := checkWordOpsWf_size sm.stmts.toList (In ++ Reg).toArray widthsF hopsWf
      simpa [List.size_toArray, List.length_append, Array.length_toList, Nat.add_assoc] using this
    let totalSlots := In.length + Reg.length + sm.stmts.size
    let t0 := tmpBaseOf totalSlots
    have hSzLeT0 : 16 + widthsF.size ≤ t0 := hSzF ▸ add16_le_tmpBase (Nat.le_refl totalSlots)
    unfold simEvalCombLExpr
    refine loadInRegAndEvalOps_wp
      (Rrest := array64 pOut out0 ⋆ R)
      (fperm% hm) rfl rfl hopsWf hOpsLe (fun ρ3 hSlot3 hpres3 _ => ?_)
    have hp2_3 : ρ3.get 2 i64 = some pOut := by
      rw [venv_get_eq_of_eq (hpres3 2 (by decide))]; rfl
    have hOutArgs := checkPortDescsWf_argsEval hSlot3 sm.outPorts t0 hSzLeT0 Out 0 hOutLe hOutPorts
    have hmOut : (array64 pOut out0 ⋆
        (array64 pIn (encodeHVec64 ins) ⋆ array64 pSt (encodeHVec64 regs) ⋆ R)) m := fperm% hm
    refine emitStoreArgs_wp (by decide) (outPortLArgs sm.outPorts Out 0)
      (encodeHVec64 (sm.evalComb ins regs)) out0 t0 ρ3 JEnv.empty _ m _
      (le16_tmpBase totalSlots) hp2_3 hOutArgs
      (by rw [houtLen, encodeHVec64_length]) hmOut (fun _ m1 _ hm1 => ?_)
    exact ⟨rfl, (1#64, ()), rfl, hQ m1 (fperm% hm1)⟩

/-- **Phase 4 Clockless Async-Reset Soundness (`qz_apply_async_resets`, `<= std3`):**
`compileSimApplyAsyncResets` refines `SimModule.applyAsyncResets` (supporting active-low /
active-high resets and arbitrary non-zero `resetVal` seeds). -/
theorem applyAsyncResets_wp_refines_simModule {In Reg Out : List Nat}
    {name : Sym} {sm : SimModule In Reg Out} {tf : LeanQbe.T.TFlatFn}
    (hchk : checkSimModuleLe64 sm = true)
    (hcomp : compileSimApplyAsyncResets name sm = .ok tf) (Γ : Env) :
    ∃ (has : tf.toFn.as = [i64, i64]) (hrs : tf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tf.toFn.as) (m : Mem 64) (Q : Post tf.toFn.rs) (X : XPost),
        simApplyAsyncResetsSpec sm (has ▸ xs) m (hrs ▸ Q) X →
        Func.wp Γ tf.toFn.body xs m Q X := by
  refine finishSimLFn_func_wp (SpecOf := simApplyAsyncResetsSpec sm) hcomp Γ ?_
  rintro ⟨pIn, pSt, ⟨⟩⟩ m Q X ⟨ins, regs, R, hm, hQ⟩
  simp only [checkSimModuleLe64, SimModule.checkWf, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨_, hrestWf⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hOpsLe⟩
  cases hopsWf : checkWordOpsWf (In ++ Reg).toArray sm.stmts.toList with
  | none => rw [hopsWf] at hrestWf; cases hrestWf
  | some widthsF =>
    rw [hopsWf] at hrestWf
    simp only [Bool.and_eq_true] at hrestWf
    rcases hrestWf with ⟨⟨⟨⟨⟨_, hRegDescs⟩, _⟩, _⟩, _⟩, _⟩
    have hSzF : widthsF.size = In.length + Reg.length + sm.stmts.size := by
      have := checkWordOpsWf_size sm.stmts.toList (In ++ Reg).toArray widthsF hopsWf
      simpa [List.size_toArray, List.length_append, Array.length_toList, Nat.add_assoc] using this
    let totalSlots := In.length + Reg.length + sm.stmts.size
    let t0 := tmpBaseOf totalSlots
    unfold simApplyAsyncResetsLExpr
    refine loadInRegAndEvalOps_wp (Rrest := R) hm rfl rfl hopsWf hOpsLe
      (fun ρ3 hSlot3 hpres3 hReg3 => ?_)
    have hInRegLe : In.length + 0 + Reg.length ≤ totalSlots := by
      rw [Nat.add_zero]; exact Nat.le_add_right _ sm.stmts.size
    have hRegLeTot : 0 + Reg.length ≤ totalSlots := by
      rw [Nat.zero_add]
      exact Nat.le_trans (Nat.le_add_left Reg.length In.length) (Nat.le_add_right _ sm.stmts.size)
    refine emitAsyncResetRegs_wp sm.regs sm.domains.size totalSlots In.length t0 hSzF
      (add16_2mul_le_tmpBase totalSlots) Reg regs 0 _ ρ3 JEnv.empty m
      hInRegLe hRegLeTot hSlot3 hRegDescs hReg3 (fun ρ4 hpres4 hNbaArgs => ?_)
    have hp1_4 : ρ4.get 1 i64 = some pSt := by
      rw [venv_get_eq_of_eq (hpres4 1 (lt_add_of_lt (lt_add_of_lt (by decide)))),
        venv_get_eq_of_eq (hpres3 1 (by decide))]
      rfl
    have hmSt : (array64 pSt (encodeHVec64 regs) ⋆ (array64 pIn (encodeHVec64 ins) ⋆ R)) m :=
      fperm% hm
    refine emitStoreArgs_wp (by decide) (nbaLArgs totalSlots Reg 0)
      (encodeHVec64 (sm.applyAsyncResets ins regs)) (encodeHVec64 regs) t0 ρ4 JEnv.empty _ m _
      (le16_tmpBase totalSlots) hp1_4 hNbaArgs
      (by rw [encodeHVec64_length, encodeHVec64_length]) hmSt (fun _ m1 _ hm1 => ?_)
    exact ⟨rfl, (1#64, ()), rfl, hQ m1 (fperm% hm1)⟩

/-- **Phase 4 Multi-Clock Coincident NBA Soundness (`qz_tick_domains_mask`, `<= std3`):**
`compileSimTickMask` refines `SimModule.stepMask`, simultaneously certifying coincident
multi-domain updates, async-reset precedence (`dfrbp`/`dfstp`), and split-bank ICG stutter. -/
theorem tickMask_wp_refines_simModule {In Reg Out : List Nat}
    {name : Sym} {sm : SimModule In Reg Out} {tf : LeanQbe.T.TFlatFn}
    (hchk : checkSimModuleLe64 sm = true)
    (hcomp : compileSimTickMask name sm = .ok tf) (Γ : Env) :
    ∃ (has : tf.toFn.as = [i64, i64, i64, i64]) (hrs : tf.toFn.rs = [i64]),
      ∀ (xs : Tup Val tf.toFn.as) (m : Mem 64) (Q : Post tf.toFn.rs) (X : XPost),
        simTickMaskSpec sm (has ▸ xs) m (hrs ▸ Q) X →
        Func.wp Γ tf.toFn.body xs m Q X := by
  refine finishSimLFn_func_wp (SpecOf := simTickMaskSpec sm) hcomp Γ ?_
  rintro ⟨pIn, pSt, pOut, domMaskV, ⟨⟩⟩ m Q X ⟨ins, regs, out0, R, houtLen, hm, hQ⟩
  simp only [checkSimModuleLe64, SimModule.checkWf, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨_, hrestWf⟩, _⟩, hdomSz⟩, _⟩, hRegLe⟩, hOutLe⟩, hOpsLe⟩
  cases hopsWf : checkWordOpsWf (In ++ Reg).toArray sm.stmts.toList with
  | none => rw [hopsWf] at hrestWf; cases hrestWf
  | some widthsF =>
    rw [hopsWf] at hrestWf
    simp only [Bool.and_eq_true] at hrestWf
    rcases hrestWf with ⟨⟨⟨⟨⟨⟨_, hDomWf⟩, hRegDescs⟩, _⟩, hOutPorts⟩, _⟩, _⟩
    have hSzF : widthsF.size = In.length + Reg.length + sm.stmts.size := by
      have := checkWordOpsWf_size sm.stmts.toList (In ++ Reg).toArray widthsF hopsWf
      simpa [List.size_toArray, List.length_append, Array.length_toList, Nat.add_assoc] using this
    let totalSlots := In.length + Reg.length + sm.stmts.size
    let t0 := tmpBaseOf totalSlots
    have hSzLeT0 : 16 + widthsF.size ≤ t0 := hSzF ▸ add16_le_tmpBase (Nat.le_refl totalSlots)
    unfold simTickMaskLExpr
    refine loadInRegAndEvalOps_wp
      (Rrest := array64 pOut out0 ⋆ R)
      (fperm% hm) rfl rfl hopsWf hOpsLe (fun ρ3 hSlot3 hpres3 hReg3 => ?_)
    have hp1_3 : ρ3.get 1 i64 = some pSt := by
      rw [venv_get_eq_of_eq (hpres3 1 (by decide))]; rfl
    have hp2_3 : ρ3.get 2 i64 = some pOut := by
      rw [venv_get_eq_of_eq (hpres3 2 (by decide))]; rfl
    have hp3_3 : ρ3.get 3 i64 = some domMaskV := by
      rw [venv_get_eq_of_eq (hpres3 3 (by decide))]; rfl
    have hOutArgs := checkPortDescsWf_argsEval hSlot3 sm.outPorts t0 hSzLeT0 Out 0 hOutLe hOutPorts
    have hmOut : (array64 pOut out0 ⋆
        (array64 pIn (encodeHVec64 ins) ⋆ array64 pSt (encodeHVec64 regs) ⋆ R)) m := fperm% hm
    refine emitStoreArgs_wp (by decide) (outPortLArgs sm.outPorts Out 0)
      (encodeHVec64 (readPortsBv (sm.evalEnv ins regs) sm.outPorts Out 0)) out0 t0
      ρ3 JEnv.empty _ m _ (le16_tmpBase totalSlots) hp2_3 hOutArgs
      (by rw [houtLen, encodeHVec64_length]) hmOut (fun ρ4 m1 hpres4 hm1 => ?_)
    have hSlot4 : SlotEnvOk ρ4 (sm.evalEnv ins regs) widthsF :=
      ⟨hSlot3.1, fun s w hsw hw => by
        have hsLt := checkSlotWidth_lt hsw
        rw [venv_get_eq_of_eq (hpres4 (16 + s)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsLt 16) hSzLeT0))]
        exact hSlot3.2 s w hsw hw⟩
    have hp1_4 : ρ4.get 1 i64 = some pSt := by
      rw [venv_get_eq_of_eq (hpres4 1 (lt_tmpBase_of_lt16 (by decide)))]; exact hp1_3
    have hp3_4 : ρ4.get 3 i64 = some domMaskV := by
      rw [venv_get_eq_of_eq (hpres4 3 (lt_tmpBase_of_lt16 (by decide)))]; exact hp3_3
    have hReg4 : ∀ j (hj : j < Reg.length),
        ρ4.get (16 + (In.length + 0 + j)) i64 =
          some ((encodeHVec64 regs)[j]'(by rw [encodeHVec64_length]; exact hj)) := by
      intro j hj
      have hlt : In.length + 0 + j < totalSlots := by
        rw [Nat.add_zero]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj In.length)
          (Nat.le_add_right _ sm.stmts.size)
      rw [venv_get_eq_of_eq (hpres4 _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt 16)
        (add16_le_tmpBase (Nat.le_refl totalSlots))))]
      exact hReg3 j hj
    have hInRegLe : In.length + 0 + Reg.length ≤ totalSlots := by
      rw [Nat.add_zero]; exact Nat.le_add_right _ sm.stmts.size
    have hRegLeTot : 0 + Reg.length ≤ totalSlots := by
      rw [Nat.zero_add]
      exact Nat.le_trans (Nat.le_add_left Reg.length In.length) (Nat.le_add_right _ sm.stmts.size)
    refine emitDomainNextRegs_wp sm.domains sm.regs domMaskV totalSlots In.length t0 hSzF
      (add16_2mul_le_tmpBase totalSlots) hdomSz hDomWf Reg regs 0 _ ρ4 JEnv.empty m1 hRegLe
      hInRegLe hRegLeTot hSlot4 hp3_4 hRegDescs hReg4 (fun ρ5 hpres5 hNbaArgs => ?_)
    have hp1_5 : ρ5.get 1 i64 = some pSt := by
      rw [venv_get_eq_of_eq (hpres5 1 (lt_add_of_lt (lt_add_of_lt (by decide))))]; exact hp1_4
    have hm1St : (array64 pSt (encodeHVec64 regs) ⋆
        (array64 pIn (encodeHVec64 ins) ⋆
          array64 pOut (encodeHVec64 (readPortsBv (sm.evalEnv ins regs) sm.outPorts Out 0)) ⋆
          R)) m1 := fperm% hm1
    refine emitStoreArgs_wp (by decide) (nbaLArgs totalSlots Reg 0)
      (encodeHVec64 (evalDomainNextAux sm.domains sm.regs (sm.evalEnv ins regs)
        domMaskV.toNat Reg regs 0))
      (encodeHVec64 regs) t0 ρ5 JEnv.empty _ m1 _ (le16_tmpBase totalSlots)
      hp1_5 hNbaArgs (by rw [encodeHVec64_length, encodeHVec64_length]) hm1St
      (fun _ m2 _ hm2 => ?_)
    refine ⟨rfl, (1#64, ()), rfl, hQ m2 ?_⟩
    dsimp only [SimModule.stepMask]
    fperm hm2

#assert_std3 simStep_wp_refines_wordModule
#assert_std3 evalComb_wp_refines_simModule
#assert_std3 applyAsyncResets_wp_refines_simModule
#assert_std3 tickMask_wp_refines_simModule

end

end LeanQbe.T.Examples.Quartz.Sim
