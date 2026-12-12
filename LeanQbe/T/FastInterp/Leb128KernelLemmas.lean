/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Leb128Kernel
public import LeanQbe.T.FastInterp.KernelProofBase
meta import Lean.Elab.Tactic

/-!
# End-to-End Soundness Proofs for `Leb128Kernel` (`LeanQbe.T.FastInterp.Leb128KernelLemmas`)

Proves soundness (`<= std3`, `0` `sorry`, `0` warnings) of generic `Leb128Kernel` (`scanLeb128U64`,
`scanLeb128I64`, unrotated & rotated loops, optional SLEB128 sign-extension tail) against
`PackedStepRel` and `VM.stepSafe`, plus `MemKernelLemmas`-compatible side-table and
`FrameLiveRel` wire theorems.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false

private meta def isAuxMatcherName : Lean.Name → Bool
  | .str _ s => s.startsWith "match_" || s.startsWith "_sparseCasesOn_"
  | _ => false

private meta def isStuckRec (e : Lean.Expr) : Bool :=
  match e.getAppFn with
  | .const (.str _ s) _ => s == "rec" || s == "casesOn" || s == "recOn"
  | _ => false

private meta def deltaHead? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  if let some e' ← Lean.Meta.unfoldDefinition? e then
    return some e'
  let .const nm us := e.getAppFn | return none
  let some ci := (← Lean.getEnv).find? nm | return none
  if !ci.hasValue then return none
  return some ((ci.instantiateValueLevelParams! us).beta e.getAppArgs)

private meta def exprBudget : Nat → Lean.Expr → Nat
  | 0, _ => 0
  | k + 1, .app f a => exprBudget (exprBudget k f) a
  | k + 1, .lam _ t b _ | k + 1, .forallE _ t b _ => exprBudget (exprBudget k t) b
  | k + 1, .letE _ t v b _ => exprBudget (exprBudget (exprBudget k t) v) b
  | k + 1, .mdata _ e | k + 1, .proj _ _ e => exprBudget k e
  | k + 1, _ => k + 1

private meta def peelSmallLets : Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | fuel + 1, e =>
    match e with
    | .letE _ _ v b _ =>
      if exprBudget 25 v > 0 then peelSmallLets fuel (b.instantiate1 v) else e
    | _ => e

private meta def stepAuxMatcher? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let e0 := peelSmallLets 8 e
  let .const nm _ := e0.getAppFn | return (if e0 == e then none else some e0)
  if !isAuxMatcherName nm then return (if e0 == e then none else some e0)
  let some next ← deltaHead? e0 | return none
  let cur := peelSmallLets 8 (← Lean.Meta.whnfCore next)
  if cur == e || isStuckRec cur then return none
  return some cur

private meta def isSkipDeltaName : Lean.Name → Bool
  | ``ite | ``dite => true
  | nm => isAuxMatcherName nm

private meta def peelReflDites (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let mut cur := peelSmallLets 8 e
  for _ in [:4] do
    if cur.isAppOfArity ``dite 5 then
      if let some (_, lhs, rhs) := (cur.getArg! 1).eq? then
        if lhs == rhs then
          let next ← Lean.Meta.whnfCore ((cur.getArg! 3).beta #[← Lean.Meta.mkEqRefl lhs])
          cur := peelSmallLets 8 next
          continue
    break
  return cur

private meta def reduceMatchHead (e : Lean.Expr) : Lean.MetaM Lean.Expr :=
  Lean.Meta.withConfig (fun c => { c with beta := true, zeta := false, iota := true }) do
    let mut cur := peelSmallLets 8 (← Lean.Meta.whnfCore (peelSmallLets 8 e))
    if let .fvar fid := cur.getAppFn then
      if let some val ← fid.getValue? then
        cur := peelSmallLets 8 (← Lean.Meta.whnfCore (val.beta cur.getAppArgs))
    else if let .const nm _ := cur.getAppFn then
      if !isSkipDeltaName nm then
        if let some e1 ← deltaHead? cur then
          cur := peelSmallLets 8 (← Lean.Meta.whnfCore (peelSmallLets 8 e1))
    for _ in [:6] do
      let c1 ← peelReflDites cur
      if let some next ← stepAuxMatcher? c1 then cur := next
      else cur := c1; break
    return cur

local syntax (name := unfoldOp) "unfold_op" ("at" ident)? : tactic
local syntax (name := unpSlot) "unp_slot" term "as" ident "at" ident : tactic

@[local tactic unpSlot]
private meta def evalUnpSlot : Lean.Elab.Tactic.Tactic := fun stx =>
  Lean.Elab.Tactic.withMainContext do
    let scr ← Lean.Elab.Tactic.elabTerm stx[1] none
    let fnName := stx[3].getId
    let fvarId ← Lean.Elab.Tactic.getFVarId stx[5]
    let g ← Lean.Elab.Tactic.getMainGoal
    let ty ← Lean.instantiateMVars (← fvarId.getType)
    let some (α, lhs, rhs) := ty.eq? | throwError "expected equality"
    let lhs' ← reduceMatchHead lhs
    let fnBody ← Lean.Meta.kabstract lhs' scr
    let scrTy ← Lean.Meta.inferType scr
    let fnExpr := Lean.mkLambda `z .default scrTy fnBody
    let g1 ← g.define fnName (← Lean.Meta.inferType fnExpr) fnExpr
    let (fId, g2) ← g1.intro1P
    let newTy := Lean.mkApp3 (Lean.mkConst ``Eq [← Lean.Meta.getLevel α]) α
      (Lean.mkApp (Lean.mkFVar fId) scr) rhs
    Lean.Elab.Tactic.replaceMainGoal [← g2.replaceLocalDeclDefEq fvarId newTy]

@[local tactic unfoldOp]
private meta def evalUnfoldOp : Lean.Elab.Tactic.Tactic := fun stx =>
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    if stx[1].isNone then
      let some (α, lhs, rhs) := (← g.getType).eq? | throwError "expected equality"
      let newTgt := Lean.mkApp3 (Lean.mkConst ``Eq [← Lean.Meta.getLevel α]) α
        (← reduceMatchHead lhs) (← reduceMatchHead rhs)
      let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar newTgt (← g.getTag)
      g.assign m
      Lean.Elab.Tactic.replaceMainGoal [m.mvarId!]
    else
      let fvarId ← Lean.Elab.Tactic.getFVarId stx[1][1]
      let ty ← Lean.instantiateMVars (← fvarId.getType)
      let some (α, lhs, rhs) := ty.eq? | throwError "expected equality hypothesis"
      let newTy := Lean.mkApp3 (Lean.mkConst ``Eq [← Lean.Meta.getLevel α]) α
        (← reduceMatchHead lhs) (← reduceMatchHead rhs)
      let g' ← g.replaceLocalDeclDefEq fvarId newTy
      Lean.Elab.Tactic.replaceMainGoal [g']

private theorem if_true_eq {α : Type _} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by split <;> first | rfl | exact absurd hp ‹_›

private theorem if_false_eq {α : Type _} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by split <;> first | rfl | exact absurd ‹_› hp

private theorem opt_none_ne_some {α : Type} {x : α} {P : Prop} (h : (none : Option α) = some x) :
    P := by cases h

private theorem opt_eq_some_isSome {β : Type} {o : Option β} {y : β} (h : o = some y) :
    o.isSome = true := by rw [h]; rfl

private theorem bool_false_ne_true (h : false = true) : False := Bool.noConfusion h

private theorem ite_eq_some_elim {p : Prop} [Decidable p] {β : Type} {y : β} {t : Option β}
    (h : (if p then t else none) = some y) : p ∧ t = some y := by
  by_cases hp : p
  · exact ⟨hp, by split at h <;> first | exact h | exact absurd hp ‹_›⟩
  · split at h <;> first | exact absurd ‹_› hp | exact opt_none_ne_some h

private theorem dite_some_eq {α β : Type} [DecidableEq α] (x : α) {c : α} {y : β}
    {t : x = c → Option β} (h : (if hx : x = c then t hx else none) = some y) : x = c := by
  by_cases hx : x = c
  · exact hx
  · rw [dite_eq_right_of_eq_false (eq_false hx)] at h; exact opt_none_ne_some h

local macro "unp_g " x:ident h:ident : tactic =>
  `(tactic| (have hd := dite_some_eq $x $h; subst hd))

/-! ## 1. Local Concrete Step Helpers -/

private abbrev lVmStep0 (P : Prog) (pc : USize) (hi mem : ByteArray)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ins : Instr) (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins) : VM.LoopOut :=
  VM.stepSafeAux P P.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi
    (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins

private theorem lPc_add1_toNat {P : Prog} (hwf : Prog.wf P = true) {pc : USize}
    (hlt : pc.toNat + 1 < P.code.size) : (pc + 1).toNat = pc.toNat + 1 := by
  have hcode : P.code.size < 2 ^ 32 := by
    unfold Prog.wf at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf.1.1.1.2
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % 2 ^ System.Platform.numBits = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, h1,
    Nat.mod_eq_of_lt (by change pc.toNat + 1 < 2 ^ System.Platform.numBits; omega)]

private theorem lSlotOk_of_lt {ns : Nat} {hi : ByteArray} (hns : ns * 8 ≤ hi.size)
    {s : Slot} (hs : s.toNat < ns) : Frame.SlotOk hi s := by unfold Frame.SlotOk; omega

private inductive LebSteps (P : Prog) :
    USize → ByteArray → ByteArray → USize → ByteArray → ByteArray → Prop where
  | one {pc pc' : USize} {hi mem hi' mem' : ByteArray} {ins : Instr}
      (hpc : pc.toNat < P.code.size) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
      (hcode : P.code[pc.toNat]'hpc = ins) (hcr : isCallOrRet ins = false)
      (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
      (hstep : lVmStep0 P pc hi mem hmem hhi ins hins = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
      LebSteps P pc hi mem pc' hi' mem'
  | trans {pc pc1 pc2 : USize} {hi mem hi1 mem1 hi2 mem2 : ByteArray} :
      LebSteps P pc hi mem pc1 hi1 mem1 → LebSteps P pc1 hi1 mem1 pc2 hi2 mem2 →
      LebSteps P pc hi mem pc2 hi2 mem2

private theorem stepBank_nonCallRet_leb {P : Prog} {c : BankCfg} {ins0 ins : Instr}
    (hmem : c.mem.size < USize.size) (hhi : c.hi.size < USize.size) (hbank : CallBankOk c.bank)
    (hins0 : VM.InstrSafe P c.toState ins0) (heq : ins0 = ins) (hcr : isCallOrRet ins = false) :
    stepBankAux P P.fns rfl P.callTables rfl P.fnStackBytes rfl P.roBase rfl
      c.pc c.hi c.mem c.bank hmem hhi hbank ins0 hins0 =
      BankOut.ofLoopOut c.bank (lVmStep0 P c.pc c.hi c.mem hmem hhi ins
        (instrSafe_nonCallRet_irrel hcr (heq ▸ hins0))) := by
  subst heq; unfold stepBankAux; simp only [hcr, ↓reduceDIte]
  rw [stepBankNonCall_eq_stepSafeAux P P.fns rfl c.pc c.hi c.mem hmem hhi _ hcr]

private theorem LebSteps.toPackedStepRel {P : Prog} {pc pc' : USize}
    {hi mem hi' mem' : ByteArray} (hl : LebSteps P pc hi mem pc' hi' mem')
    {bank : CallBank} (hbank : CallBankOk bank) :
    PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pc' hi' mem' bank) := by
  induction hl with
  | @one pc1 pc1' hi1 mem1 hi1' mem1' ins1 hpc hmem hhi hcode hcr hins hstep =>
    have hc : BankSafe P ⟨pc1, hi1, mem1, bank⟩ :=
      ⟨hpc, hmem, hhi, hbank, by rw [hcode]; exact instrSafe_nonCallRet_irrel hcr hins⟩
    refine .one hc _ ?_
    unfold stepBank
    rw [stepBank_nonCallRet_leb hc.hmem hc.hhi hc.hbank hc.hins hcode hcr, hstep]; rfl
  | trans _ _ ih1 ih2 => exact PackedStepRel.append ih1 ih2

private theorem stepSafe_leb_aux {P : Prog} {s : VM.State} {ins0 ins : Instr}
    (hmem : s.mem.size < USize.size) (hhi : s.hi.size < USize.size)
    (hins0 : VM.InstrSafe P s ins0) (heq : ins0 = ins) (hcr : isCallOrRet ins = false)
    {pc' : USize} {hi' mem' : ByteArray}
    (hstep : lVmStep0 P s.pc s.hi s.mem hmem hhi ins
      (instrSafe_nonCallRet_irrel hcr (heq ▸ hins0)) = .next pc' hi' mem' ⟨[], [], 0, 0⟩) :
    (VM.stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩ hmem hhi
      (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins0 hins0).toStepOut =
      .next ⟨pc', hi', mem', s.stk, s.retCount⟩ := by
  subst heq
  obtain ⟨pc1, hi1, mem1, hA, hB⟩ := stepSafeAux_nonCallRet_next s.pc s.hi s.mem
    ⟨s.stk, [], s.retCount, 0⟩ ⟨[], [], 0, 0⟩ hmem hhi
    (fun _ hx => by cases hx) (fun _ hx => by cases hx) ins0 hcr hins0
    (instrSafe_nonCallRet_irrel hcr hins0)
  dsimp only [lVmStep0] at hstep; rw [hB] at hstep
  injection hstep with hp hh hm _; subst hp; subst hh; subst hm; rw [hA]

private theorem LebSteps.toVMSafeSteps {P : Prog} {pc pc' : USize}
    {hi mem hi' mem' : ByteArray} (hl : LebSteps P pc hi mem pc' hi' mem')
    (stk : List VM.SavedFrame) (rc : UInt16) :
    VMSafeSteps P ⟨pc, hi, mem, stk, rc⟩ ⟨pc', hi', mem', stk, rc⟩ := by
  induction hl with
  | @one pc1 pc1' hi1 mem1 hi1' mem1' ins1 hpc hmem hhi hcode hcr hins hstep =>
    have hs : VM.SafeStep P ⟨pc1, hi1, mem1, stk, rc⟩ :=
      ⟨hpc, hmem, hhi, by
        rw [show P.code.uget pc1 hpc = ins1 from hcode]; exact instrSafe_nonCallRet_irrel hcr hins⟩
    exact .one hs (stepSafe_leb_aux hs.hmem hs.hhi hs.hins hcode hcr hstep)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private def lGetSlotD (hi : ByteArray) (s : Slot) : UInt64 :=
  if h : s.toNat * 8 + 7 < hi.size ∧ hi.size < USize.size then Frame.get hi s h.1 h.2 else 0

private theorem lGetSlotD_eq {hi : ByteArray} {s : Slot}
    (hs : Frame.SlotOk hi s) (hhi : hi.size < USize.size) :
    lGetSlotD hi s = Frame.get hi s hs hhi := by
  have hs' : s.toNat * 8 + 7 < hi.size := hs
  unfold lGetSlotD; simp only [hs', hhi, and_self, ↓reduceDIte]

private theorem lGetSlotD_set {hi : ByteArray} {d s : Slot} {v : UInt64}
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size) :
    lGetSlotD (Frame.set hi d v hd hhi) s = if s = d then v else lGetSlotD hi s := by
  have hsz := Frame.set_size hi d v hd hhi
  have hhi' : (Frame.set hi d v hd hhi).size < USize.size := hsz ▸ hhi
  by_cases heq : s = d
  · subst heq
    have hs' : Frame.SlotOk (Frame.set hi s v hd hhi) s := by
      unfold Frame.SlotOk; rw [hsz]; exact hd
    rw [lGetSlotD_eq hs' hhi', Frame.get_set_same]; simp
  · simp only [heq, ↓reduceIte]; by_cases hs : s.toNat * 8 + 7 < hi.size
    · have hs' : Frame.SlotOk (Frame.set hi d v hd hhi) s := by
        unfold Frame.SlotOk; rw [hsz]; exact hs
      rw [lGetSlotD_eq hs' hhi', lGetSlotD_eq hs hhi,
        Frame.get_set_other hi d s v (Ne.symm heq) hd hs hhi]
    · have hs' : ¬ s.toNat * 8 + 7 < (Frame.set hi d v hd hhi).size := by rw [hsz]; exact hs
      unfold lGetSlotD; simp only [hs, hs', false_and, ↓reduceDIte]

private theorem lFrameSet_size (hi : ByteArray) (d : Slot) (v : UInt64)
    (hd : d.toNat * 8 + 7 < hi.size) (hhi : hi.size < USize.size) :
    (Frame.set hi d v hd hhi).size = hi.size := Frame.set_size hi d v hd hhi

private theorem lGetSlotD_set_raw (hi : ByteArray) (d s : Slot) (v : UInt64)
    (hd : d.toNat * 8 + 7 < hi.size) (hhi : hi.size < USize.size) :
    lGetSlotD (Frame.set hi d v hd hhi) s = if s = d then v else lGetSlotD hi s :=
  lGetSlotD_set hd hhi

private theorem lCode_at {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {ins : Instr}
    (hk : slice[k]? = some ins) :
    ∃ hlt : fn.entry.toNat + k < P.code.size, P.code[fn.entry.toNat + k]'hlt = ins := by
  subst hslice
  have hsz : (extractSlice P.code fn).size = fn.codeLen.toNat := extractSlice_size P.code fn
  have hkLt : k < (extractSlice P.code fn).size :=
    Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at hk
  have hlt : fn.entry.toNat + k < P.code.size := by omega
  refine ⟨hlt, ?_⟩
  rw [Array.getElem?_eq_getElem hkLt] at hk
  have hget := Option.some.inj hk
  rw [← hget, extractSlice_get (by omega)]
  simp [Array.getD, hlt]

private theorem lCode_at_pc {P : Prog} {fn : FnInfo} {slice : Array Instr}
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) {k : Nat} {ins : Instr} {pc : USize}
    (hk : slice[k]? = some ins) (hpc : pc.toNat = fn.entry.toNat + k) :
    ∃ hlt : pc.toNat < P.code.size, P.code[pc.toNat]'hlt = ins := by
  obtain ⟨hlt, hc⟩ := lCode_at hbound hslice hk
  refine ⟨hpc ▸ hlt, ?_⟩
  have hcongr : ∀ {a b : Nat} (ha : a < P.code.size) (hb : b < P.code.size),
      a = b → P.code[a]'ha = P.code[b]'hb := fun _ _ h => by subst h; rfl
  exact (hcongr (hpc ▸ hlt) hlt hpc).trans hc

private theorem lVmEvalCmp_ult (a b : UInt64) :
    VM.vmEvalCmp 2 0 a b = (decide (a < b)).toUInt64 := by
  unfold VM.vmEvalCmp
  simp only [show ¬ ((2 : UInt8) < 2) by decide, show (2 : UInt8) < 6 by decide,
    show (((2 : UInt8) - 2 == 1) || ((2 : UInt8) - 2 == 2)) = false by decide,
    show ((2 : UInt8) &&& 1).toUInt64 = 0 by decide, Bool.false_eq_true, ↓reduceIte]
  by_cases h : a < b <;> simp [h] <;> decide

private theorem lU64_and_all1 (x : UInt64) : x &&& 0xffffffffffffffff = x :=
  UInt64.toNat.inj (by
    rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt])

private theorem lU64_toUSize_eq {mem : ByteArray} (hmem : mem.size < USize.size)
    {ptr : UInt64} (hptr : ptr.toNat < mem.size) :
    ptr.toUSize.toNat = ptr.toNat := by
  have hsz2 : mem.size < 2 ^ System.Platform.numBits := hmem
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (by omega)]

private theorem lLd1_eq_getElem {mem : ByteArray} (hmem : mem.size < USize.size)
    {ptr : UInt64} (hptr : ptr.toNat < mem.size) (h : ptr.toUSize.toNat < mem.size) :
    ld1 mem ptr.toUSize h = (mem[ptr.toNat]'hptr).toUInt64 := by
  unfold ld1; congr 1
  simp only [ByteArray.uget, ByteArray.getElem_eq_getElem_data]
  have heq := lU64_toUSize_eq hmem hptr
  have hcongr : ∀ {a b : Nat} (ha : a < mem.data.size) (hb : b < mem.data.size),
      a = b → mem.data[a]'ha = mem.data[b]'hb := fun _ _ e => by subst e; rfl
  exact hcongr h hptr heq

/-! ## 2. Block-Level Execution Lemmas (End-Check, Core Body, SLEB128 Tail) -/

private structure LebValProps (ns : Nat) (liveIn : Array (Array Bool))
    (d : Leb128KernelDesc) : Prop where
  ptrEnd : d.sPtr ≠ d.sEnd
  ptrAcc : d.sPtr ≠ d.sAcc
  ptrSh : d.sPtr ≠ d.sSh
  endAcc : d.sEnd ≠ d.sAcc
  endSh : d.sEnd ≠ d.sSh
  accSh : d.sAcc ≠ d.sSh
  bytePtr : d.sByte ≠ d.sPtr
  byteEnd : d.sByte ≠ d.sEnd
  byteAcc : d.sByte ≠ d.sAcc
  byteSh : d.sByte ≠ d.sSh
  loPtr : d.sLo ≠ d.sPtr
  loEnd : d.sLo ≠ d.sEnd
  loAcc : d.sLo ≠ d.sAcc
  loSh : d.sLo ≠ d.sSh
  loByte : d.sLo ≠ d.sByte
  tmpPtr : d.sTmp ≠ d.sPtr
  tmpEnd : d.sTmp ≠ d.sEnd
  tmpAcc : d.sTmp ≠ d.sAcc
  tmpSh : d.sTmp ≠ d.sSh
  ptrLt : d.sPtr.toNat < ns
  endLt : d.sEnd.toNat < ns
  accLt : d.sAcc.toNat < ns
  shLt : d.sSh.toNat < ns
  byteLt : d.sByte.toNat < ns
  loLt : d.sLo.toNat < ns
  tmpLt : d.sTmp.toNat < ns
  maxPos : 0 < d.maxShift
  maxLe : d.maxShift ≤ 70
  doneSz : (liveIn.getD d.doneOff #[]).size = ns
  doneDeadB : (liveIn.getD d.doneOff #[]).getD d.sByte.toNat false = false
  doneDeadL : (liveIn.getD d.doneOff #[]).getD d.sLo.toNat false = false
  doneDeadT : (liveIn.getD d.doneOff #[]).getD d.sTmp.toNat false = false
  failSz : (liveIn.getD d.failOff #[]).size = ns
  failDeadB : (liveIn.getD d.failOff #[]).getD d.sByte.toNat false = false
  failDeadL : (liveIn.getD d.failOff #[]).getD d.sLo.toNat false = false
  failDeadT : (liveIn.getD d.failOff #[]).getD d.sTmp.toNat false = false

private theorem validateLeb128Desc_props {ns : Nat} {liveIn : Array (Array Bool)}
    {d d' : Leb128KernelDesc}
    (hv : validateLeb128Desc ns liveIn d = some d') :
    d' = d ∧ LebValProps ns liveIn d := by
  unfold validateLeb128Desc at hv
  dsimp only at hv
  split at hv
  · rename_i hc
    injection hv with hEq; subst hEq
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq,
      beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
    exact ⟨rfl, {
      ptrEnd := h1.1.1.1.1.1, ptrAcc := h1.1.1.1.1.2, ptrSh := h1.1.1.1.2,
      endAcc := h1.1.1.2, endSh := h1.1.2, accSh := h1.2,
      bytePtr := h2.1.1.1.1.1.1.1.1.1.1.1.1, byteEnd := h2.1.1.1.1.1.1.1.1.1.1.1.2,
      byteAcc := h2.1.1.1.1.1.1.1.1.1.1.2, byteSh := h2.1.1.1.1.1.1.1.1.1.2,
      loPtr := h2.1.1.1.1.1.1.1.1.2, loEnd := h2.1.1.1.1.1.1.1.2,
      loAcc := h2.1.1.1.1.1.1.2, loSh := h2.1.1.1.1.1.2, loByte := h2.1.1.1.1.2,
      tmpPtr := h2.1.1.1.2, tmpEnd := h2.1.1.2, tmpAcc := h2.1.2, tmpSh := h2.2,
      ptrLt := h3.1.1.1.1.1.1, endLt := h3.1.1.1.1.1.2, accLt := h3.1.1.1.1.2,
      shLt := h3.1.1.1.2, byteLt := h3.1.1.2, loLt := h3.1.2, tmpLt := h3.2,
      maxPos := h4, maxLe := h5,
      doneSz := h6.1.1.1, doneDeadB := h6.1.1.2, doneDeadL := h6.1.2, doneDeadT := h6.2,
      failSz := h7.1.1.1, failDeadB := h7.1.1.2, failDeadL := h7.1.2, failDeadT := h7.2
    }⟩
  · cases hv

/-- Slots outside `{sPtr, sAcc, sSh, sByte, sLo, sTmp}` are preserved. -/
private def LebUntouched (d : Leb128KernelDesc) (s : Slot) : Prop :=
  s ≠ d.sPtr ∧ s ≠ d.sAcc ∧ s ≠ d.sSh ∧ s ≠ d.sByte ∧ s ≠ d.sLo ∧ s ≠ d.sTmp

private theorem exec_ptrEndBranch {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off failOff : Nat} {sPtr sEnd : Slot} {ptrCmpGe : Bool}
    {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size)
    (hinsSome : ∃ ins, slice[off]? = some ins ∧
      matchPtrEndBranch? fn.entry.toNat slice.size ins = some (sPtr, sEnd, ptrCmpGe, failOff))
    (hsPtr : sPtr.toNat < fn.numSlots.toNat) (hsEnd : sEnd.toNat < fn.numSlots.toNat)
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size) :
    ∃ pc', pc'.toNat = fn.entry.toNat +
        (if leb128AtEnd ptrCmpGe (lGetSlotD hi sPtr) (lGetSlotD hi sEnd) then failOff
         else off + 1) ∧
      LebSteps P pc hi mem pc' hi mem := by
  obtain ⟨ins, hget, hm⟩ := hinsSome
  obtain ⟨hpcLt, hcode'⟩ := lCode_at_pc hbound hslice hget hpc
  have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
  have hpc1 : (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
    rw [lPc_add1_toNat hwf (by omega), hpc]; omega
  have hOkP := lSlotOk_of_lt hns hsPtr
  have hOkE := lSlotOk_of_lt hns hsEnd
  cases ins <;> (unfold_op at hm; try exact opt_none_ne_some hm)
  case jeq p e tgt =>
    obtain ⟨hle, hm⟩ := ite_eq_some_elim hm; try dsimp only at hm
    obtain ⟨_, hm⟩ := ite_eq_some_elim hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    refine ⟨if Frame.get hi p hOkP hhi == Frame.get hi e hOkE hhi then tgt.toUSize else pc + 1,
      ?_, .one hpcLt hmem hhi hcode' rfl ⟨hOkP, hOkE⟩ rfl⟩
    rw [lGetSlotD_eq hOkP hhi, lGetSlotD_eq hOkE hhi]
    unfold leb128AtEnd; simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rw [UInt32.toNat_toUSize]; omega
    · exact hpc1
  case juge p e tgt =>
    obtain ⟨hle, hm⟩ := ite_eq_some_elim hm; try dsimp only at hm
    obtain ⟨_, hm⟩ := ite_eq_some_elim hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
    refine ⟨if Frame.get hi e hOkE hhi ≤ Frame.get hi p hOkP hhi then tgt.toUSize else pc + 1,
      ?_, .one hpcLt hmem hhi hcode' rfl ⟨hOkP, hOkE⟩ rfl⟩
    rw [lGetSlotD_eq hOkP hhi, lGetSlotD_eq hOkE hhi]
    unfold leb128AtEnd; simp only [↓reduceIte, decide_eq_true_eq]
    split
    · rw [UInt32.toNat_toUSize]; omega
    · exact hpc1

private theorem matchPtrEndBranch?_lt {fnEntry sliceSz : Nat} {ins : Instr}
    {sPtr sEnd : Slot} {ptrCmpGe : Bool} {failOff : Nat}
    (hend : matchPtrEndBranch? fnEntry sliceSz ins = some (sPtr, sEnd, ptrCmpGe, failOff)) :
    failOff < sliceSz := by
  cases ins <;> (unfold_op at hend; try exact opt_none_ne_some hend)
  all_goals
    obtain ⟨_, hend⟩ := ite_eq_some_elim hend; try dsimp only at hend
    obtain ⟨hlt, hend⟩ := ite_eq_some_elim hend
    cases Option.some.inj hend; exact hlt

private theorem matchLeb128Core?_unpack {slice : Array Instr} {off : Nat}
    {sPtr sAcc sSh sByte sLo : Slot}
    (h : matchLeb128Core? slice off = some (sPtr, sAcc, sSh, sByte, sLo)) :
    slice[off]? = some (.ld1 sByte sPtr 0xff) ∧
    slice[off + 1]? = some (.addI sPtr sPtr 1 0xffffffffffffffff) ∧
    slice[off + 2]? = some (.andI sLo sByte 0x7f) ∧
    slice[off + 3]? = some (.shlM sLo sLo sSh 64 0xffffffffffffffff) ∧
    (slice[off + 4]? = some (.or sAcc sAcc sLo) ∨ slice[off + 4]? = some (.or sAcc sLo sAcc)) := by
  unfold_op at h
  unp_slot slice[off]? as FC0 at h
  rcases h0 : slice[off]? with _ | i0 <;> rw [h0] at h; · exact opt_none_ne_some h
  let P0 : Instr → Prop := fun x => ∃ sB sP m0, x = .ld1 sB sP m0
  by_cases hi0 : P0 i0; rotate_left
  · have hok := opt_eq_some_isSome h; clear h h0
    exfalso; cases i0 <;> first | exact hi0 ⟨_, _, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi0 with ⟨sB, sP, m0, rfl⟩; clear P0; unp_g m0 h; unfold_op at h; clear FC0
  unp_slot slice[off + 1]? as FC1 at h
  rcases h1 : slice[off + 1]? with _ | i1 <;> rw [h1] at h; · exact opt_none_ne_some h
  let P1 : Instr → Prop := fun x => ∃ sP1 sP2 imm1 m1, x = .addI sP1 sP2 imm1 m1
  by_cases hi1 : P1 i1; rotate_left
  · have hok := opt_eq_some_isSome h; clear h h1
    exfalso; cases i1 <;> first | exact hi1 ⟨_, _, _, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi1 with ⟨sP1, sP2, imm1, m1, rfl⟩; clear P1
  unp_g imm1 h; unp_g m1 h; unfold_op at h; clear FC1
  unp_slot slice[off + 2]? as FC2 at h
  rcases h2 : slice[off + 2]? with _ | i2 <;> rw [h2] at h; · exact opt_none_ne_some h
  let P2 : Instr → Prop := fun x => ∃ sL sB1 imm2, x = .andI sL sB1 imm2
  by_cases hi2 : P2 i2; rotate_left
  · have hok := opt_eq_some_isSome h; clear h h2
    exfalso; cases i2 <;> first | exact hi2 ⟨_, _, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi2 with ⟨sL, sB1, imm2, rfl⟩; clear P2; unp_g imm2 h; unfold_op at h; clear FC2
  unp_slot slice[off + 3]? as FC3 at h
  rcases h3 : slice[off + 3]? with _ | i3 <;> rw [h3] at h; · exact opt_none_ne_some h
  let P3 : Instr → Prop := fun x => ∃ sL1 sL2 sS n3 m3, x = .shlM sL1 sL2 sS n3 m3
  by_cases hi3 : P3 i3; rotate_left
  · have hok := opt_eq_some_isSome h; clear h h3
    exfalso; cases i3 <;> first | exact hi3 ⟨_, _, _, _, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi3 with ⟨sL1, sL2, sS, n3, m3, rfl⟩; clear P3
  unp_g n3 h; unp_g m3 h; unfold_op at h; clear FC3
  unp_slot slice[off + 4]? as FC4 at h
  rcases h4 : slice[off + 4]? with _ | i4 <;> rw [h4] at h; · exact opt_none_ne_some h
  let P4 : Instr → Prop := fun x => ∃ sA sX sY, x = .or sA sX sY
  by_cases hi4 : P4 i4; rotate_left
  · have hok := opt_eq_some_isSome h; clear h h4
    exfalso; cases i4 <;> first | exact hi4 ⟨_, _, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi4 with ⟨sA, sX, sY, rfl⟩; clear P4; unfold_op at h; clear FC4; try dsimp only at h
  obtain ⟨hc, h⟩ := ite_eq_some_elim h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hor⟩ := hc
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem matchSleb128Tail?_unpack {fnEntry : Nat} {slice : Array Instr}
    {loopDoneOff doneOff : Nat} {sAcc sSh sByte sLo sTmp : Slot}
    (h : matchSleb128Tail? fnEntry slice loopDoneOff sAcc sSh sByte sLo sTmp = some doneOff) :
    doneOff = loopDoneOff + 7 ∧ doneOff < slice.size ∧
    (∃ donePc0, slice[loopDoneOff]? = some (.jntst sByte 0x40 donePc0) ∧
      fnEntry ≤ donePc0.toNat ∧ donePc0.toNat - fnEntry = doneOff) ∧
    slice[loopDoneOff + 1]? = some (.addI sSh sSh 7 0xffffffffffffffff) ∧
    slice[loopDoneOff + 2]? = some (.cmpI 2 sTmp sSh 64 0) ∧
    (∃ donePc1, slice[loopDoneOff + 3]? = some (.jeqI sTmp 0 donePc1) ∧
      fnEntry ≤ donePc1.toNat ∧ donePc1.toNat - fnEntry = doneOff) ∧
    slice[loopDoneOff + 4]? = some (.movI sLo 0xffffffffffffffff) ∧
    slice[loopDoneOff + 5]? = some (.shlM sLo sLo sSh 64 0xffffffffffffffff) ∧
    (slice[loopDoneOff + 6]? = some (.or sAcc sAcc sLo) ∨
      slice[loopDoneOff + 6]? = some (.or sAcc sLo sAcc)) := by
  unfold_op at h
  have ⟨hlt, hT⟩ := ite_eq_some_elim h; clear h
  unp_slot slice[loopDoneOff]? as FT0 at hT
  rcases h0 : slice[loopDoneOff]? with _ | i0 <;> rw [h0] at hT; · exact opt_none_ne_some hT
  let P0 : Instr → Prop := fun x => ∃ sB0 imm0 donePc0, x = .jntst sB0 imm0 donePc0
  by_cases hi0 : P0 i0; rotate_left
  · have hok := opt_eq_some_isSome hT; clear hT h0
    exfalso; cases i0 <;> first | exact hi0 ⟨_, _, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi0 with ⟨sB0, imm0, donePc0, rfl⟩; clear P0; unp_g imm0 hT; unfold_op at hT; clear FT0
  have ⟨hc0, hT⟩ := ite_eq_some_elim hT
  unp_slot slice[loopDoneOff + 1]? as FT1 at hT
  rcases h1 : slice[loopDoneOff + 1]? with _ | i1 <;> rw [h1] at hT; · exact opt_none_ne_some hT
  let P1 : Instr → Prop := fun x => ∃ sS1 sS2 imm1 m1, x = .addI sS1 sS2 imm1 m1
  by_cases hi1 : P1 i1; rotate_left
  · have hok := opt_eq_some_isSome hT; clear hT h1
    exfalso; cases i1 <;> first | exact hi1 ⟨_, _, _, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi1 with ⟨sS1, sS2, imm1, m1, rfl⟩; clear P1
  unp_g imm1 hT; unp_g m1 hT; unfold_op at hT; clear FT1
  have ⟨hc1, hT⟩ := ite_eq_some_elim hT
  unp_slot slice[loopDoneOff + 2]? as FT2 at hT
  rcases h2 : slice[loopDoneOff + 2]? with _ | i2 <;> rw [h2] at hT; · exact opt_none_ne_some hT
  let P2 : Instr → Prop := fun x => ∃ cc2 sT0 sS3 imm2 sh2, x = .cmpI cc2 sT0 sS3 imm2 sh2
  by_cases hi2 : P2 i2; rotate_left
  · have hok := opt_eq_some_isSome hT; clear hT h2
    exfalso; cases i2 <;> first | exact hi2 ⟨_, _, _, _, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi2 with ⟨cc2, sT0, sS3, imm2, sh2, rfl⟩; clear P2
  unp_g cc2 hT; unp_g imm2 hT; unp_g sh2 hT; unfold_op at hT; clear FT2
  have ⟨hc2, hT⟩ := ite_eq_some_elim hT
  unp_slot slice[loopDoneOff + 3]? as FT3 at hT
  rcases h3 : slice[loopDoneOff + 3]? with _ | i3 <;> rw [h3] at hT; · exact opt_none_ne_some hT
  let P3 : Instr → Prop := fun x => ∃ sT1 imm3 donePc1, x = .jeqI sT1 imm3 donePc1
  by_cases hi3 : P3 i3; rotate_left
  · have hok := opt_eq_some_isSome hT; clear hT h3
    exfalso; cases i3 <;> first | exact hi3 ⟨_, _, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi3 with ⟨sT1, imm3, donePc1, rfl⟩; clear P3; unp_g imm3 hT; unfold_op at hT; clear FT3
  have ⟨hc3, hT⟩ := ite_eq_some_elim hT
  unp_slot slice[loopDoneOff + 4]? as FT4 at hT
  rcases h4 : slice[loopDoneOff + 4]? with _ | i4 <;> rw [h4] at hT; · exact opt_none_ne_some hT
  let P4 : Instr → Prop := fun x => ∃ sL0 imm4, x = .movI sL0 imm4
  by_cases hi4 : P4 i4; rotate_left
  · have hok := opt_eq_some_isSome hT; clear hT h4
    exfalso; cases i4 <;> first | exact hi4 ⟨_, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi4 with ⟨sL0, imm4, rfl⟩; clear P4; unp_g imm4 hT; unfold_op at hT; clear FT4
  have ⟨hc4, hT⟩ := ite_eq_some_elim hT
  unp_slot slice[loopDoneOff + 5]? as FT5 at hT
  rcases h5 : slice[loopDoneOff + 5]? with _ | i5 <;> rw [h5] at hT; · exact opt_none_ne_some hT
  let P5 : Instr → Prop := fun x => ∃ sL1 sL2 sS4 n5 m5, x = .shlM sL1 sL2 sS4 n5 m5
  by_cases hi5 : P5 i5; rotate_left
  · have hok := opt_eq_some_isSome hT; clear hT h5
    exfalso; cases i5 <;> first | exact hi5 ⟨_, _, _, _, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi5 with ⟨sL1, sL2, sS4, n5, m5, rfl⟩; clear P5
  unp_g n5 hT; unp_g m5 hT; unfold_op at hT; clear FT5
  have ⟨hc5, hT⟩ := ite_eq_some_elim hT
  unp_slot slice[loopDoneOff + 6]? as FT6 at hT
  rcases h6 : slice[loopDoneOff + 6]? with _ | i6 <;> rw [h6] at hT; · exact opt_none_ne_some hT
  let P6 : Instr → Prop := fun x => ∃ sA0 sX sY, x = .or sA0 sX sY
  by_cases hi6 : P6 i6; rotate_left
  · have hok := opt_eq_some_isSome hT; clear hT h6
    exfalso; cases i6 <;> first | exact hi6 ⟨_, _, _, rfl⟩ | exact bool_false_ne_true hok
  rcases hi6 with ⟨sA0, sX, sY, rfl⟩; clear P6; unfold_op at hT; clear FT6
  obtain ⟨hc6, h⟩ := ite_eq_some_elim hT
  injection h with hd; subst hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hc0 hc1 hc2 hc3 hc4 hc5 hc6
  obtain ⟨⟨rfl, hle0⟩, hsub0⟩ := hc0
  obtain ⟨rfl, rfl⟩ := hc1
  obtain ⟨rfl, rfl⟩ := hc2
  obtain ⟨⟨rfl, hle1⟩, hsub1⟩ := hc3
  subst hc4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc5
  obtain ⟨rfl, hor⟩ := hc6
  refine ⟨rfl, hlt, ⟨donePc0, rfl, hle0, hsub0⟩, rfl, rfl, ⟨donePc1, rfl, hle1, hsub1⟩,
    rfl, rfl, ?_⟩
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem lIte_eq {α : Type} {d : Slot} {a b : α} : (if d = d then a else b) = a := by simp

private theorem lIte_ne {α : Type} {s d : Slot} {a b : α} (h : s ≠ d) :
    (if s = d then a else b) = b := by simp [h]

private theorem lSet_opaque {hi : ByteArray} {d : Slot} {v : UInt64}
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size) :
    ∃ hi' : ByteArray, hi' = Frame.set hi d v hd hhi ∧ hi'.size = hi.size ∧
      ∀ s, lGetSlotD hi' s = if s = d then v else lGetSlotD hi s :=
  ⟨Frame.set hi d v hd hhi, rfl, Frame.set_size .., fun _ => lGetSlotD_set hd hhi⟩

private theorem exec_leb128Core {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {off : Nat} {d : Leb128KernelDesc} {pc : USize}
    {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size)
    (hvp : LebValProps fn.numSlots.toNat liveIn d)
    (hcore : matchLeb128Core? slice off = some (d.sPtr, d.sAcc, d.sSh, d.sByte, d.sLo))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 5 < slice.size)
    (hptrIn : (lGetSlotD hi d.sPtr).toNat < mem.size) :
    let b := mem[(lGetSlotD hi d.sPtr).toNat]'hptrIn
    let ptr1 := lGetSlotD hi d.sPtr + 1
    let acc1 := lGetSlotD hi d.sAcc ||| ((b.toUInt64 &&& 0x7f) <<< lGetSlotD hi d.sSh)
    ∃ pc' hi', pc'.toNat = fn.entry.toNat + (off + 5) ∧
      LebSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
      lGetSlotD hi' d.sPtr = ptr1 ∧
      lGetSlotD hi' d.sAcc = acc1 ∧
      lGetSlotD hi' d.sSh = lGetSlotD hi d.sSh ∧
      lGetSlotD hi' d.sEnd = lGetSlotD hi d.sEnd ∧
      lGetSlotD hi' d.sByte = b.toUInt64 ∧
      (∀ s, LebUntouched d s → lGetSlotD hi' s = lGetSlotD hi s) := by
  obtain ⟨h0, h1, h2, h3, h4or⟩ := matchLeb128Core?_unpack hcore
  have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
  have hpc1E : (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
    rw [lPc_add1_toNat hwf (by omega), hpc]; omega
  have hpc2E : (pc + 1 + 1).toNat = fn.entry.toNat + (off + 2) := by
    rw [lPc_add1_toNat hwf (by omega), hpc1E]; omega
  have hpc3E : (pc + 1 + 1 + 1).toNat = fn.entry.toNat + (off + 3) := by
    rw [lPc_add1_toNat hwf (by omega), hpc2E]; omega
  have hpc4E : (pc + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (off + 4) := by
    rw [lPc_add1_toNat hwf (by omega), hpc3E]; omega
  have hpc5E : (pc + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (off + 5) := by
    rw [lPc_add1_toNat hwf (by omega), hpc4E]; omega
  obtain ⟨hpc0, hc0⟩ := lCode_at_pc hbound hslice h0 hpc
  obtain ⟨hpc1, hc1⟩ := lCode_at_pc hbound hslice h1 hpc1E
  obtain ⟨hpc2, hc2⟩ := lCode_at_pc hbound hslice h2 hpc2E
  obtain ⟨hpc3, hc3⟩ := lCode_at_pc hbound hslice h3 hpc3E
  -- Step 0: ld1 sByte sPtr 0xff
  have hOkB0 := lSlotOk_of_lt hns hvp.byteLt
  have hOkP0 := lSlotOk_of_lt hns hvp.ptrLt
  have hptrUsz : (Frame.get hi d.sPtr hOkP0 hhi).toUSize.toNat < mem.size := by
    rw [← lGetSlotD_eq hOkP0 hhi, lU64_toUSize_eq hmem hptrIn]; exact hptrIn
  have hins0 : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (.ld1 d.sByte d.sPtr 0xff) :=
    ⟨hOkB0, hOkP0, fun _ _ => hptrUsz⟩
  let b := mem[(lGetSlotD hi d.sPtr).toNat]'hptrIn
  have hvB : (ld1 mem (Frame.get hi d.sPtr hOkP0 hhi).toUSize hptrUsz) &&& 0xff = b.toUInt64 := by
    have hld : ld1 mem (Frame.get hi d.sPtr hOkP0 hhi).toUSize hptrUsz = b.toUInt64 := by
      have hge := lGetSlotD_eq hOkP0 hhi
      have hptrIn' : (Frame.get hi d.sPtr hOkP0 hhi).toNat < mem.size := hge ▸ hptrIn
      have h1 := lLd1_eq_getElem hmem hptrIn' hptrUsz
      refine h1.trans (congrArg UInt8.toUInt64 ?_)
      have hcongr : ∀ {a c : Nat} (ha : a < mem.size) (hc : c < mem.size),
          a = c → mem[a]'ha = mem[c]'hc := fun _ _ e => by subst e; rfl
      exact hcongr hptrIn' hptrIn (congrArg UInt64.toNat hge.symm)
    rw [hld, u8_toUInt64_and_ff]
  obtain ⟨hi1, hhi1Eq, hsz1, hg1⟩ := lSet_opaque (v := b.toUInt64) hOkB0 hhi
  have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
  have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1.symm ▸ hns
  have hs0 : LebSteps P pc hi mem (pc + 1) hi1 mem :=
    .one hpc0 hmem hhi hc0 rfl hins0
      (by dsimp only [lVmStep0, VM.stepSafeAux]; rw [hvB, hhi1Eq])
  -- Step 1: addI sPtr sPtr 1 0xffff..
  have hOkP1 := lSlotOk_of_lt hns1 hvp.ptrLt
  have hp1Eq : lGetSlotD hi1 d.sPtr = lGetSlotD hi d.sPtr := by rw [hg1, lIte_ne hvp.bytePtr.symm]
  let ptr1 := lGetSlotD hi d.sPtr + 1
  obtain ⟨hi2, hhi2Eq, hsz2', hg2⟩ := lSet_opaque (v := ptr1) hOkP1 hhi1
  have hsz2 : hi2.size = hi.size := hsz2'.trans hsz1
  have hhi2 : hi2.size < USize.size := hsz2 ▸ hhi
  have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := hsz2.symm ▸ hns
  have hs1 : LebSteps P (pc + 1) hi1 mem (pc + 1 + 1) hi2 mem :=
    .one hpc1 hmem hhi1 hc1 rfl ⟨hOkP1, hOkP1⟩
      (by dsimp only [lVmStep0, VM.stepSafeAux, ptr1]
          rw [← lGetSlotD_eq hOkP1 hhi1, hp1Eq, lU64_and_all1, hhi2Eq])
  -- Step 2: andI sLo sByte 0x7f
  have hOkL2 := lSlotOk_of_lt hns2 hvp.loLt
  have hOkB2 := lSlotOk_of_lt hns2 hvp.byteLt
  have hb2Eq : lGetSlotD hi2 d.sByte = b.toUInt64 := by
    rw [hg2, lIte_ne hvp.bytePtr, hg1, lIte_eq]
  obtain ⟨hi3, hhi3Eq, hsz3', hg3⟩ := lSet_opaque (v := b.toUInt64 &&& 0x7f) hOkL2 hhi2
  have hsz3 : hi3.size = hi.size := hsz3'.trans hsz2
  have hhi3 : hi3.size < USize.size := hsz3 ▸ hhi
  have hns3 : fn.numSlots.toNat * 8 ≤ hi3.size := hsz3.symm ▸ hns
  have hs2 : LebSteps P (pc + 1 + 1) hi2 mem (pc + 1 + 1 + 1) hi3 mem :=
    .one hpc2 hmem hhi2 hc2 rfl ⟨hOkL2, hOkB2⟩
      (by dsimp only [lVmStep0, VM.stepSafeAux]; rw [← lGetSlotD_eq hOkB2 hhi2, hb2Eq, hhi3Eq])
  -- Step 3: shlM sLo sLo sSh 64 0xffff..
  have hOkL3 := lSlotOk_of_lt hns3 hvp.loLt
  have hOkS3 := lSlotOk_of_lt hns3 hvp.shLt
  have hl3Eq : lGetSlotD hi3 d.sLo = b.toUInt64 &&& 0x7f := by rw [hg3, lIte_eq]
  have hs3Eq : lGetSlotD hi3 d.sSh = lGetSlotD hi d.sSh := by
    rw [hg3, lIte_ne hvp.loSh.symm, hg2, lIte_ne hvp.ptrSh.symm, hg1, lIte_ne hvp.byteSh.symm]
  let loSh := (b.toUInt64 &&& 0x7f) <<< lGetSlotD hi d.sSh
  obtain ⟨hi4, hhi4Eq, hsz4', hg4⟩ := lSet_opaque (v := loSh) hOkL3 hhi3
  have hsz4 : hi4.size = hi.size := hsz4'.trans hsz3
  have hhi4 : hi4.size < USize.size := hsz4 ▸ hhi
  have hns4 : fn.numSlots.toNat * 8 ≤ hi4.size := hsz4.symm ▸ hns
  have hs3 : LebSteps P (pc + 1 + 1 + 1) hi3 mem (pc + 1 + 1 + 1 + 1) hi4 mem :=
    .one hpc3 hmem hhi3 hc3 rfl ⟨hOkL3, hOkL3, hOkS3⟩
      (by dsimp only [lVmStep0, VM.stepSafeAux, loSh]
          rw [← lGetSlotD_eq hOkL3 hhi3, ← lGetSlotD_eq hOkS3 hhi3, hl3Eq, hs3Eq,
            lU64_and_all1, show (64 : UInt8).toUInt64 = 64 from rfl, u64_shl_mod64, hhi4Eq])
  -- Step 4: or sAcc sX sY
  have hOkA4 := lSlotOk_of_lt hns4 hvp.accLt
  have hOkL4 := lSlotOk_of_lt hns4 hvp.loLt
  have ha4Eq : lGetSlotD hi4 d.sAcc = lGetSlotD hi d.sAcc := by
    rw [hg4, lIte_ne hvp.loAcc.symm, hg3, lIte_ne hvp.loAcc.symm,
      hg2, lIte_ne hvp.ptrAcc.symm, hg1, lIte_ne hvp.byteAcc.symm]
  have hl4Eq : lGetSlotD hi4 d.sLo = loSh := by rw [hg4, lIte_eq]
  let acc1 := lGetSlotD hi d.sAcc ||| loSh
  obtain ⟨hi5, hhi5Eq, hsz5', hg5⟩ := lSet_opaque (v := acc1) hOkA4 hhi4
  have hsz5 : hi5.size = hi.size := hsz5'.trans hsz4
  have hs4 : LebSteps P (pc + 1 + 1 + 1 + 1) hi4 mem (pc + 1 + 1 + 1 + 1 + 1) hi5 mem := by
    rcases h4or with h4 | h4
    · obtain ⟨hpc4, hc4⟩ := lCode_at_pc hbound hslice h4 hpc4E
      exact .one hpc4 hmem hhi4 hc4 rfl ⟨hOkA4, hOkA4, hOkL4⟩
        (by dsimp only [lVmStep0, VM.stepSafeAux, acc1]
            rw [← lGetSlotD_eq hOkA4 hhi4, ← lGetSlotD_eq hOkL4 hhi4, ha4Eq, hl4Eq, hhi5Eq])
    · obtain ⟨hpc4, hc4⟩ := lCode_at_pc hbound hslice h4 hpc4E
      exact .one hpc4 hmem hhi4 hc4 rfl ⟨hOkA4, hOkL4, hOkA4⟩
        (by dsimp only [lVmStep0, VM.stepSafeAux, acc1]
            rw [← lGetSlotD_eq hOkA4 hhi4, ← lGetSlotD_eq hOkL4 hhi4, ha4Eq, hl4Eq,
              UInt64.or_comm, hhi5Eq])
  refine ⟨pc + 1 + 1 + 1 + 1 + 1, hi5, hpc5E,
    .trans hs0 (.trans hs1 (.trans hs2 (.trans hs3 hs4))), hsz5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg5, lIte_ne hvp.ptrAcc, hg4, lIte_ne hvp.loPtr.symm, hg3, lIte_ne hvp.loPtr.symm,
      hg2, lIte_eq]
  · rw [hg5, lIte_eq]
  · rw [hg5, lIte_ne hvp.accSh.symm, hg4, lIte_ne hvp.loSh.symm, hs3Eq]
  · rw [hg5, lIte_ne hvp.endAcc, hg4, lIte_ne hvp.loEnd.symm, hg3, lIte_ne hvp.loEnd.symm,
      hg2, lIte_ne hvp.ptrEnd.symm, hg1, lIte_ne hvp.byteEnd.symm]
  · rw [hg5, lIte_ne hvp.byteAcc, hg4, lIte_ne hvp.loByte.symm, hg3, lIte_ne hvp.loByte.symm, hb2Eq]
  · intro s ⟨h1, h2, _, h4, h5, _⟩
    rw [hg5, lIte_ne h2, hg4, lIte_ne h5, hg3, lIte_ne h5, hg2, lIte_ne h1, hg1, lIte_ne h4]

private theorem exec_sleb128Tail {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {loopDoneOff doneOff : Nat} {d : Leb128KernelDesc}
    {pc : USize} {hi mem : ByteArray} {b : UInt8}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hvp : LebValProps fn.numSlots.toNat liveIn d)
    (htail : matchSleb128Tail? fn.entry.toNat slice loopDoneOff d.sAcc d.sSh d.sByte d.sLo d.sTmp =
      some doneOff)
    (hpc : pc.toNat = fn.entry.toNat + loopDoneOff)
    (hbyte : lGetSlotD hi d.sByte = b.toUInt64) :
    let r0 : Leb128Result :=
      { exit := .done, ptr := lGetSlotD hi d.sPtr, acc := lGetSlotD hi d.sAcc,
        sh := lGetSlotD hi d.sSh, lastByte := b }
    let r1 := applySleb128SignExt r0
    ∃ pc' hi', pc'.toNat = fn.entry.toNat + doneOff ∧
      LebSteps P pc hi mem pc' hi' mem ∧ hi'.size = hi.size ∧
      lGetSlotD hi' d.sPtr = r1.ptr ∧
      lGetSlotD hi' d.sAcc = r1.acc ∧
      lGetSlotD hi' d.sSh = r1.sh ∧
      (∀ s, LebUntouched d s → lGetSlotD hi' s = lGetSlotD hi s) := by
  obtain ⟨rfl, hdoneLt, ⟨tgt0, h0, hle0, hsub0⟩, h1, h2, ⟨tgt1, h3, hle1, hsub1⟩, h4, h5, h6or⟩ :=
    matchSleb128Tail?_unpack htail
  have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
  have hpc1E : (pc + 1).toNat = fn.entry.toNat + (loopDoneOff + 1) := by
    rw [lPc_add1_toNat hwf (by omega), hpc]; omega
  have hpc2E : (pc + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 2) := by
    rw [lPc_add1_toNat hwf (by omega), hpc1E]; omega
  have hpc3E : (pc + 1 + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 3) := by
    rw [lPc_add1_toNat hwf (by omega), hpc2E]; omega
  have hpc4E : (pc + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 4) := by
    rw [lPc_add1_toNat hwf (by omega), hpc3E]; omega
  have hpc5E : (pc + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 5) := by
    rw [lPc_add1_toNat hwf (by omega), hpc4E]; omega
  have hpc6E : (pc + 1 + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 6) := by
    rw [lPc_add1_toNat hwf (by omega), hpc5E]; omega
  have hpc7E : (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (loopDoneOff + 7) := by
    rw [lPc_add1_toNat hwf (by omega), hpc6E]; omega
  obtain ⟨hpc0, hc0⟩ := lCode_at_pc hbound hslice h0 hpc
  obtain ⟨hpc1, hc1⟩ := lCode_at_pc hbound hslice h1 hpc1E
  obtain ⟨hpc2, hc2⟩ := lCode_at_pc hbound hslice h2 hpc2E
  obtain ⟨hpc3, hc3⟩ := lCode_at_pc hbound hslice h3 hpc3E
  obtain ⟨hpc4, hc4⟩ := lCode_at_pc hbound hslice h4 hpc4E
  obtain ⟨hpc5, hc5⟩ := lCode_at_pc hbound hslice h5 hpc5E
  have hOkB0 := lSlotOk_of_lt hns hvp.byteLt
  have hbitEq : ((Frame.get hi d.sByte hOkB0 hhi &&& 0x40) == 0) = ((b &&& 0x40) == 0) := by
    rw [← lGetSlotD_eq hOkB0 hhi, hbyte]
    exact u8_and_eq_zero_iff_u64 b 0x40
  dsimp only [applySleb128SignExt, withSlebExt]
  by_cases hb40 : ((b &&& 0x40) == 0) = true
  · simp only [hb40, ↓reduceIte]
    have hs0 : LebSteps P pc hi mem tgt0.toUSize hi mem :=
      .one hpc0 hmem hhi hc0 rfl hOkB0
        (by dsimp only [lVmStep0, VM.stepSafeAux]; rw [hbitEq, hb40]; simp)
    exact ⟨tgt0.toUSize, hi, by rw [UInt32.toNat_toUSize]; omega, hs0, rfl, rfl, rfl, rfl,
      fun _ _ => rfl⟩
  · simp only [hb40, Bool.false_eq_true, ↓reduceIte]
    have hs0 : LebSteps P pc hi mem (pc + 1) hi mem :=
      .one hpc0 hmem hhi hc0 rfl hOkB0
        (by dsimp only [lVmStep0, VM.stepSafeAux]
            rw [hbitEq, Bool.eq_false_iff.mpr hb40]; simp)
    -- Step 1: addI sSh sSh 7 0xffff..
    have hOkS0 := lSlotOk_of_lt hns hvp.shLt
    let sh1 := lGetSlotD hi d.sSh + 7
    obtain ⟨hi1, hhi1Eq, hsz1, hg1⟩ := lSet_opaque (v := sh1) hOkS0 hhi
    have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
    have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1.symm ▸ hns
    have hs1 : LebSteps P (pc + 1) hi mem (pc + 1 + 1) hi1 mem :=
      .one hpc1 hmem hhi hc1 rfl ⟨hOkS0, hOkS0⟩
        (by dsimp only [lVmStep0, VM.stepSafeAux, sh1]
            rw [← lGetSlotD_eq hOkS0 hhi, lU64_and_all1, hhi1Eq])
    -- Step 2: cmpI 2 sTmp sSh 64 0
    have hOkT1 := lSlotOk_of_lt hns1 hvp.tmpLt
    have hOkS1 := lSlotOk_of_lt hns1 hvp.shLt
    have hs1Eq : lGetSlotD hi1 d.sSh = sh1 := by rw [hg1, lIte_eq]
    let cVal := (decide (sh1 < 64)).toUInt64
    obtain ⟨hi2, hhi2Eq, hsz2', hg2⟩ := lSet_opaque (v := cVal) hOkT1 hhi1
    have hsz2 : hi2.size = hi.size := hsz2'.trans hsz1
    have hhi2 : hi2.size < USize.size := hsz2 ▸ hhi
    have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := hsz2.symm ▸ hns
    have hs2 : LebSteps P (pc + 1 + 1) hi1 mem (pc + 1 + 1 + 1) hi2 mem :=
      .one hpc2 hmem hhi1 hc2 rfl ⟨hOkT1, hOkS1⟩
        (by dsimp only [lVmStep0, VM.stepSafeAux, cVal]
            rw [← lGetSlotD_eq hOkS1 hhi1, hs1Eq, lVmEvalCmp_ult, hhi2Eq])
    -- Step 3: jeqI sTmp 0 tgt1
    have hOkT2 := lSlotOk_of_lt hns2 hvp.tmpLt
    have ht2Eq : lGetSlotD hi2 d.sTmp = cVal := by rw [hg2, lIte_eq]
    by_cases hlt64 : lGetSlotD hi d.sSh + 7 < 64
    · simp only [hlt64, ↓reduceIte]
      have hc1Eq : cVal = 1 := by simp only [cVal, sh1, hlt64, decide_true]; decide
      have hs3 : LebSteps P (pc + 1 + 1 + 1) hi2 mem (pc + 1 + 1 + 1 + 1) hi2 mem :=
        .one hpc3 hmem hhi2 hc3 rfl hOkT2
          (by dsimp only [lVmStep0, VM.stepSafeAux]
              rw [← lGetSlotD_eq hOkT2 hhi2, ht2Eq, hc1Eq]
              simp only [show ((1 : UInt64) == 0) = false by decide,
                Bool.false_eq_true, ↓reduceIte])
      -- Step 4: movI sLo 0xffff..
      have hOkL2 := lSlotOk_of_lt hns2 hvp.loLt
      obtain ⟨hi3, hhi3Eq, hsz3', hg3⟩ :=
        lSet_opaque (v := (0xffffffffffffffff : UInt64)) hOkL2 hhi2
      have hsz3 : hi3.size = hi.size := hsz3'.trans hsz2
      have hhi3 : hi3.size < USize.size := hsz3 ▸ hhi
      have hns3 : fn.numSlots.toNat * 8 ≤ hi3.size := hsz3.symm ▸ hns
      have hs4 : LebSteps P (pc + 1 + 1 + 1 + 1) hi2 mem (pc + 1 + 1 + 1 + 1 + 1) hi3 mem :=
        .one hpc4 hmem hhi2 hc4 rfl hOkL2 (by dsimp only [lVmStep0, VM.stepSafeAux]; rw [hhi3Eq])
      -- Step 5: shlM sLo sLo sSh 64 0xffff..
      have hOkL3 := lSlotOk_of_lt hns3 hvp.loLt
      have hOkS3 := lSlotOk_of_lt hns3 hvp.shLt
      have hl3Eq : lGetSlotD hi3 d.sLo = 0xffffffffffffffff := by rw [hg3, lIte_eq]
      have hs3Eq : lGetSlotD hi3 d.sSh = sh1 := by
        rw [hg3, lIte_ne hvp.loSh.symm, hg2, lIte_ne hvp.tmpSh.symm, hs1Eq]
      obtain ⟨hi4, hhi4Eq, hsz4', hg4⟩ :=
        lSet_opaque (v := (0xffffffffffffffff : UInt64) <<< sh1) hOkL3 hhi3
      have hsz4 : hi4.size = hi.size := hsz4'.trans hsz3
      have hhi4 : hi4.size < USize.size := hsz4 ▸ hhi
      have hns4 : fn.numSlots.toNat * 8 ≤ hi4.size := hsz4.symm ▸ hns
      have hs5 : LebSteps P (pc + 1 + 1 + 1 + 1 + 1) hi3 mem
          (pc + 1 + 1 + 1 + 1 + 1 + 1) hi4 mem :=
        .one hpc5 hmem hhi3 hc5 rfl ⟨hOkL3, hOkL3, hOkS3⟩
          (by dsimp only [lVmStep0, VM.stepSafeAux]
              rw [← lGetSlotD_eq hOkL3 hhi3, ← lGetSlotD_eq hOkS3 hhi3, hl3Eq, hs3Eq,
                lU64_and_all1, show (64 : UInt8).toUInt64 = 64 from rfl, u64_shl_mod64, hhi4Eq])
      -- Step 6: or sAcc sX sY
      have hOkA4 := lSlotOk_of_lt hns4 hvp.accLt
      have hOkL4 := lSlotOk_of_lt hns4 hvp.loLt
      have ha4Eq : lGetSlotD hi4 d.sAcc = lGetSlotD hi d.sAcc := by
        rw [hg4, lIte_ne hvp.loAcc.symm, hg3, lIte_ne hvp.loAcc.symm,
          hg2, lIte_ne hvp.tmpAcc.symm, hg1, lIte_ne hvp.accSh]
      have hl4Eq : lGetSlotD hi4 d.sLo = 0xffffffffffffffff <<< sh1 := by rw [hg4, lIte_eq]
      obtain ⟨hi5, hhi5Eq, hsz5', hg5⟩ :=
        lSet_opaque (v := lGetSlotD hi d.sAcc ||| (0xffffffffffffffff <<< sh1)) hOkA4 hhi4
      have hsz5 : hi5.size = hi.size := hsz5'.trans hsz4
      have hs6 : LebSteps P (pc + 1 + 1 + 1 + 1 + 1 + 1) hi4 mem
          (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi5 mem := by
        rcases h6or with h6 | h6
        · obtain ⟨hpc6, hc6⟩ := lCode_at_pc hbound hslice h6 hpc6E
          exact .one hpc6 hmem hhi4 hc6 rfl ⟨hOkA4, hOkA4, hOkL4⟩
            (by dsimp only [lVmStep0, VM.stepSafeAux]
                rw [← lGetSlotD_eq hOkA4 hhi4, ← lGetSlotD_eq hOkL4 hhi4, ha4Eq, hl4Eq, hhi5Eq])
        · obtain ⟨hpc6, hc6⟩ := lCode_at_pc hbound hslice h6 hpc6E
          exact .one hpc6 hmem hhi4 hc6 rfl ⟨hOkA4, hOkL4, hOkA4⟩
            (by dsimp only [lVmStep0, VM.stepSafeAux]
                rw [← lGetSlotD_eq hOkA4 hhi4, ← lGetSlotD_eq hOkL4 hhi4, ha4Eq, hl4Eq,
                  UInt64.or_comm, hhi5Eq])
      refine ⟨pc + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi5, hpc7E,
        .trans hs0 (.trans hs1 (.trans hs2 (.trans hs3 (.trans hs4 (.trans hs5 hs6))))), hsz5,
        ?_, ?_, ?_, ?_⟩
      · rw [hg5, lIte_ne hvp.ptrAcc, hg4, lIte_ne hvp.loPtr.symm, hg3, lIte_ne hvp.loPtr.symm,
          hg2, lIte_ne hvp.tmpPtr.symm, hg1, lIte_ne hvp.ptrSh]
      · rw [hg5, lIte_eq]
      · rw [hg5, lIte_ne hvp.accSh.symm, hg4, lIte_ne hvp.loSh.symm, hs3Eq]
      · intro s ⟨_, h2, h3, _, h5, h6⟩
        rw [hg5, lIte_ne h2, hg4, lIte_ne h5, hg3, lIte_ne h5, hg2, lIte_ne h6, hg1, lIte_ne h3]
    · simp only [hlt64, ↓reduceIte]
      have hc0Eq : cVal = 0 := by simp only [cVal, sh1, hlt64, decide_false]; decide
      have hs3 : LebSteps P (pc + 1 + 1 + 1) hi2 mem tgt1.toUSize hi2 mem :=
        .one hpc3 hmem hhi2 hc3 rfl hOkT2
          (by dsimp only [lVmStep0, VM.stepSafeAux]
              rw [← lGetSlotD_eq hOkT2 hhi2, ht2Eq, hc0Eq]
              simp only [beq_self_eq_true, ↓reduceIte])
      refine ⟨tgt1.toUSize, hi2, by rw [UInt32.toNat_toUSize]; omega,
        .trans hs0 (.trans hs1 (.trans hs2 hs3)), hsz2, ?_, ?_, ?_, ?_⟩
      · rw [hg2, lIte_ne hvp.tmpPtr.symm, hg1, lIte_ne hvp.ptrSh]
      · rw [hg2, lIte_ne hvp.tmpAcc.symm, hg1, lIte_ne hvp.accSh]
      · rw [hg2, lIte_ne hvp.tmpSh.symm, hs1Eq]
      · intro s ⟨_, _, h3, _, _, h6⟩
        rw [hg2, lIte_ne h6, hg1, lIte_ne h3]

/-! ## 3. Loop Soundness (Unrotated & Rotated) -/

/-- Specification of the continuation/exit loop for unrotated LEB128 from `hdr`. -/
private structure UnrotStruct (fnEntry : Nat) (slice : Array Instr)
    (d : Leb128KernelDesc) (loopDoneOff : Nat) : Prop where
  endBr : ∃ ins, slice[d.headerOff]? = some ins ∧
    matchPtrEndBranch? fnEntry slice.size ins = some (d.sPtr, d.sEnd, d.ptrCmpGe, d.failOff)
  core : matchLeb128Core? slice (d.headerOff + 1) = some (d.sPtr, d.sAcc, d.sSh, d.sByte, d.sLo)
  jntst : ∃ donePc, slice[d.headerOff + 6]? = some (.jntst d.sByte 0x80 donePc) ∧
    fnEntry ≤ donePc.toNat ∧ donePc.toNat - fnEntry = loopDoneOff
  addSh : slice[d.headerOff + 7]? = some (.addI d.sSh d.sSh 7 0xffffffffffffffff)
  cmpSh : slice[d.headerOff + 8]? = some (.cmpI 2 d.sTmp d.sSh d.maxShift 0)
  jnzBack : ∃ backPc, slice[d.headerOff + 9]? = some (.jnz d.sTmp backPc) ∧
    fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = d.headerOff
  ovFail : d.headerOff + 10 = d.failOff ∨
    ∃ ovPc, slice[d.headerOff + 10]? = some (.jmp ovPc) ∧
      fnEntry ≤ ovPc.toNat ∧ ovPc.toNat - fnEntry = d.failOff
  doneLt : loopDoneOff < slice.size
  failLt : d.failOff < slice.size
  hdrEndLt : d.headerOff + 9 < slice.size
  tailOk : (d.signExt = false ∧ d.doneOff = loopDoneOff) ∨
    (d.signExt = true ∧
      matchSleb128Tail? fnEntry slice loopDoneOff d.sAcc d.sSh d.sByte d.sLo d.sTmp =
        some d.doneOff)

/-- Specification of the continuation/exit loop for rotated LEB128 from `hdr` / `contOff`. -/
private structure RotStruct (fnEntry : Nat) (slice : Array Instr)
    (d : Leb128KernelDesc) (loopDoneOff : Nat) : Prop where
  core : matchLeb128Core? slice d.headerOff = some (d.sPtr, d.sAcc, d.sSh, d.sByte, d.sLo)
  jtst : ∃ contPc, slice[d.headerOff + 5]? = some (.jtst d.sByte 0x80 contPc) ∧
    fnEntry ≤ contPc.toNat ∧ contPc.toNat - fnEntry = d.contOff
  loopDoneEq : loopDoneOff = d.headerOff + 6
  loopDoneLt : loopDoneOff < slice.size
  addSh : slice[d.contOff]? = some (.addI d.sSh d.sSh 7 0xffffffffffffffff)
  cmpSh : slice[d.contOff + 1]? = some (.cmpI 2 d.sTmp d.sSh d.maxShift 0)
  jeqFail : ∃ failPc0, slice[d.contOff + 2]? = some (.jeqI d.sTmp 0 failPc0) ∧
    fnEntry ≤ failPc0.toNat ∧ failPc0.toNat - fnEntry = d.failOff
  endBr : ∃ ins, slice[d.contOff + 3]? = some ins ∧
    matchPtrEndBranch? fnEntry slice.size ins = some (d.sPtr, d.sEnd, d.ptrCmpGe, d.failOff)
  jmpBack : ∃ backPc, slice[d.contOff + 4]? = some (.jmp backPc) ∧
    fnEntry ≤ backPc.toNat ∧ backPc.toNat - fnEntry = d.headerOff
  contEndLt : d.contOff + 4 < slice.size
  tailOk : (d.signExt = false ∧ d.doneOff = loopDoneOff) ∨
    (d.signExt = true ∧
      matchSleb128Tail? fnEntry slice loopDoneOff d.sAcc d.sSh d.sByte d.sLo d.sTmp =
        some d.doneOff)

private theorem lScanLeb128Cont_zero {mem : ByteArray} {ptr endPtr acc sh maxShift : UInt64}
    {ptrCmpGe : Bool} {r : Leb128Result}
    (h : scanLeb128Cont mem ptr endPtr acc sh maxShift ptrCmpGe 0 = some r) : False := by
  unfold scanLeb128Cont at h
  split at h
  · unfold scanLeb128ContUSize at h
    have hz : USize.ofNat 0 = 0 := USize.toNat_inj.mp (by rw [USize.toNat_ofNat']; simp)
    rw [hz] at h
    simp only [beq_self_eq_true, ↓reduceDIte] at h
    cases h
  · unfold scanLeb128ContLarge at h
    cases h

private theorem unrot_cont_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {d : Leb128KernelDesc} {loopDoneOff : Nat}
    {mem : ByteArray} (hwf : Prog.wf P = true)
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) (hmem : mem.size < USize.size)
    (hvp : LebValProps fn.numSlots.toNat liveIn d)
    (hus : UnrotStruct fn.entry.toNat slice d loopDoneOff) :
    ∀ (rem : Nat) (pc : USize) (hi : ByteArray) (r : Leb128Result),
      fn.numSlots.toNat * 8 ≤ hi.size → hi.size < USize.size →
      pc.toNat = fn.entry.toNat + d.headerOff →
      scanLeb128Cont mem (lGetSlotD hi d.sPtr) (lGetSlotD hi d.sEnd)
        (lGetSlotD hi d.sAcc) (lGetSlotD hi d.sSh) d.maxShift d.ptrCmpGe rem = some r →
      ∃ pcEnd hiEnd,
        pcEnd.toNat = fn.entry.toNat +
          (match r.exit with | .done => loopDoneOff | .fail => d.failOff) ∧
        LebSteps P pc hi mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
        lGetSlotD hiEnd d.sPtr = r.ptr ∧
        lGetSlotD hiEnd d.sAcc = r.acc ∧
        lGetSlotD hiEnd d.sSh = r.sh ∧
        (r.exit = .done → lGetSlotD hiEnd d.sByte = r.lastByte.toUInt64) ∧
        (∀ s, LebUntouched d s → lGetSlotD hiEnd s = lGetSlotD hi s) := by
  have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h; exact False.elim (lScanLeb128Cont_zero h)
  | succ rem' ih =>
    intro pc hi r hns hhi hpc hscan
    rw [scanLeb128Cont_succ] at hscan
    -- Step 0: ptrEndBranch at hdr
    obtain ⟨pc1, hpc1, hs0⟩ := exec_ptrEndBranch hwf hbound hslice hns hhi hmem hus.endBr
      hvp.ptrLt hvp.endLt hpc (by have := hus.hdrEndLt; omega)
    by_cases hend : leb128AtEnd d.ptrCmpGe (lGetSlotD hi d.sPtr) (lGetSlotD hi d.sEnd) = true
    · simp only [hend, ↓reduceIte, Option.some.injEq] at hscan hpc1
      subst hscan
      exact ⟨pc1, hi, hpc1, hs0, rfl, rfl, rfl, rfl, (fun h => by cases h), fun _ _ => rfl⟩
    · simp only [hend, Bool.false_eq_true, ↓reduceIte] at hscan hpc1
      split at hscan; rotate_left; cases hscan
      rename_i hptrIn
      -- Steps 1..5: LEB128 core at hdr + 1
      obtain ⟨pc6, hi6, hpc6, hsCore, hsz6, hP6, hA6, hS6, hE6, hB6, hU6⟩ :=
        exec_leb128Core hwf hbound hslice hns hhi hmem hvp hus.core hpc1
          (by have := hus.hdrEndLt; omega) hptrIn
      have hhi6 : hi6.size < USize.size := hsz6 ▸ hhi
      have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := hsz6.symm ▸ hns
      -- Step 6: jntst sByte 0x80 donePc
      obtain ⟨donePc, hjn, hdle, hdsub⟩ := hus.jntst
      obtain ⟨hpc6Lt, hc6⟩ := lCode_at_pc hbound hslice hjn hpc6
      have hOkB6 := lSlotOk_of_lt hns6 hvp.byteLt
      have hbit80 : ((Frame.get hi6 d.sByte hOkB6 hhi6 &&& 0x80) == 0) =
          (((mem[(lGetSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) := by
        rw [← lGetSlotD_eq hOkB6 hhi6, hB6]; exact u8_and_eq_zero_iff_u64 _ 0x80
      by_cases hb80 : (((mem[(lGetSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) = true
      · simp only [hb80, ↓reduceIte, Option.some.injEq] at hscan; subst hscan
        have hs6 : LebSteps P pc6 hi6 mem donePc.toUSize hi6 mem :=
          .one hpc6Lt hmem hhi6 hc6 rfl hOkB6
            (by dsimp only [lVmStep0, VM.stepSafeAux]; rw [hbit80, hb80]; simp)
        exact ⟨donePc.toUSize, hi6, by dsimp only; rw [UInt32.toNat_toUSize]; omega,
          .trans hs0 (.trans hsCore hs6), hsz6, hP6, hA6, hS6, (fun _ => hB6), hU6⟩
      · simp only [hb80, Bool.false_eq_true, ↓reduceIte] at hscan
        have hpc7E : (pc6 + 1).toNat = fn.entry.toNat + (d.headerOff + 7) := by
          rw [lPc_add1_toNat hwf (by have := hus.hdrEndLt; omega), hpc6]; omega
        have hs6 : LebSteps P pc6 hi6 mem (pc6 + 1) hi6 mem :=
          .one hpc6Lt hmem hhi6 hc6 rfl hOkB6
            (by dsimp only [lVmStep0, VM.stepSafeAux]
                rw [hbit80, Bool.eq_false_iff.mpr hb80]; simp)
        -- Step 7: addI sSh sSh 7 0xffff..
        obtain ⟨hpc7Lt, hc7⟩ := lCode_at_pc hbound hslice hus.addSh hpc7E
        have hOkS6 := lSlotOk_of_lt hns6 hvp.shLt
        let sh1 := lGetSlotD hi d.sSh + 7
        obtain ⟨hi7, hhi7Eq, hsz7', hg7⟩ := lSet_opaque (v := sh1) hOkS6 hhi6
        have hsz7 : hi7.size = hi.size := hsz7'.trans hsz6
        have hhi7 : hi7.size < USize.size := hsz7 ▸ hhi
        have hns7 : fn.numSlots.toNat * 8 ≤ hi7.size := hsz7.symm ▸ hns
        have hpc8E : (pc6 + 1 + 1).toNat = fn.entry.toNat + (d.headerOff + 8) := by
          rw [lPc_add1_toNat hwf (by have := hus.hdrEndLt; omega), hpc7E]; omega
        have hs7 : LebSteps P (pc6 + 1) hi6 mem (pc6 + 1 + 1) hi7 mem :=
          .one hpc7Lt hmem hhi6 hc7 rfl ⟨hOkS6, hOkS6⟩
            (by dsimp only [lVmStep0, VM.stepSafeAux, sh1]
                rw [← lGetSlotD_eq hOkS6 hhi6, hS6, lU64_and_all1, hhi7Eq])
        -- Step 8: cmpI 2 sTmp sSh maxShift 0
        obtain ⟨hpc8Lt, hc8⟩ := lCode_at_pc hbound hslice hus.cmpSh hpc8E
        have hOkT7 := lSlotOk_of_lt hns7 hvp.tmpLt
        have hOkS7 := lSlotOk_of_lt hns7 hvp.shLt
        have hS7Eq : lGetSlotD hi7 d.sSh = sh1 := by rw [hg7, lIte_eq]
        let cVal := (decide (sh1 < d.maxShift)).toUInt64
        obtain ⟨hi8, hhi8Eq, hsz8', hg8⟩ := lSet_opaque (v := cVal) hOkT7 hhi7
        have hsz8 : hi8.size = hi.size := hsz8'.trans hsz7
        have hhi8 : hi8.size < USize.size := hsz8 ▸ hhi
        have hns8 : fn.numSlots.toNat * 8 ≤ hi8.size := hsz8.symm ▸ hns
        have hpc9E : (pc6 + 1 + 1 + 1).toNat = fn.entry.toNat + (d.headerOff + 9) := by
          rw [lPc_add1_toNat hwf (by have := hus.hdrEndLt; omega), hpc8E]; omega
        have hs8 : LebSteps P (pc6 + 1 + 1) hi7 mem (pc6 + 1 + 1 + 1) hi8 mem :=
          .one hpc8Lt hmem hhi7 hc8 rfl ⟨hOkT7, hOkS7⟩
            (by dsimp only [lVmStep0, VM.stepSafeAux, cVal]
                rw [← lGetSlotD_eq hOkS7 hhi7, hS7Eq, lVmEvalCmp_ult, hhi8Eq])
        -- Step 9: jnz sTmp backPc
        obtain ⟨backPc, hjnz, hble, hbsub⟩ := hus.jnzBack
        obtain ⟨hpc9Lt, hc9⟩ := lCode_at_pc hbound hslice hjnz hpc9E
        have hOkT8 := lSlotOk_of_lt hns8 hvp.tmpLt
        have hT8Eq : lGetSlotD hi8 d.sTmp = cVal := by rw [hg8, lIte_eq]
        have hP8 : lGetSlotD hi8 d.sPtr = lGetSlotD hi d.sPtr + 1 := by
          rw [hg8, lIte_ne hvp.tmpPtr.symm, hg7, lIte_ne hvp.ptrSh, hP6]
        have hE8 : lGetSlotD hi8 d.sEnd = lGetSlotD hi d.sEnd := by
          rw [hg8, lIte_ne hvp.tmpEnd.symm, hg7, lIte_ne hvp.endSh, hE6]
        have hA8 : lGetSlotD hi8 d.sAcc =
            lGetSlotD hi d.sAcc |||
              (((mem[(lGetSlotD hi d.sPtr).toNat]'hptrIn).toUInt64 &&& 0x7f) <<<
                lGetSlotD hi d.sSh) := by
          rw [hg8, lIte_ne hvp.tmpAcc.symm, hg7, lIte_ne hvp.accSh, hA6]
        have hS8 : lGetSlotD hi8 d.sSh = sh1 := by rw [hg8, lIte_ne hvp.tmpSh.symm, hS7Eq]
        have hU8 : ∀ s, LebUntouched d s → lGetSlotD hi8 s = lGetSlotD hi s := by
          intro s hu; rw [hg8, lIte_ne hu.2.2.2.2.2, hg7, lIte_ne hu.2.2.1, hU6 s hu]
        by_cases hltMax : lGetSlotD hi d.sSh + 7 < d.maxShift
        · simp only [hltMax, ↓reduceIte] at hscan
          have hc1Eq : cVal = 1 := by simp only [cVal, sh1, hltMax, decide_true]; decide
          have hs9 : LebSteps P (pc6 + 1 + 1 + 1) hi8 mem backPc.toUSize hi8 mem :=
            .one hpc9Lt hmem hhi8 hc9 rfl hOkT8
              (by dsimp only [lVmStep0, VM.stepSafeAux]
                  rw [← lGetSlotD_eq hOkT8 hhi8, hT8Eq, hc1Eq]
                  simp only [show ((1 : UInt64) != 0) = true by decide, ↓reduceIte])
          have hscan' : scanLeb128Cont mem (lGetSlotD hi8 d.sPtr) (lGetSlotD hi8 d.sEnd)
              (lGetSlotD hi8 d.sAcc) (lGetSlotD hi8 d.sSh) d.maxShift d.ptrCmpGe rem' = some r := by
            rw [hP8, hE8, hA8, hS8]; exact hscan
          obtain ⟨pcEnd, hiEnd, hpcE, hsRest, hszE, hPE, hAE, hSE, hBE, hUE⟩ :=
            ih backPc.toUSize hi8 r hns8 hhi8 (by rw [UInt32.toNat_toUSize]; omega) hscan'
          exact ⟨pcEnd, hiEnd, hpcE,
            .trans hs0 (.trans hsCore (.trans hs6 (.trans hs7 (.trans hs8 (.trans hs9 hsRest))))),
            hszE.trans hsz8, hPE, hAE, hSE, hBE, fun s hu => (hUE s hu).trans (hU8 s hu)⟩
        · simp only [hltMax, ↓reduceIte, Option.some.injEq] at hscan; subst hscan
          have hc0Eq : cVal = 0 := by simp only [cVal, sh1, hltMax, decide_false]; decide
          have hpc10Lt : (pc6 + 1 + 1 + 1).toNat + 1 < P.code.size := by
            rcases hus.ovFail with h10 | ⟨ovPc, h10, _, _⟩
            · have := hus.failLt; omega
            · obtain ⟨hlt10, _⟩ := lCode_at hbound hslice h10; omega
          have hpc10E : (pc6 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (d.headerOff + 10) := by
            rw [lPc_add1_toNat hwf hpc10Lt, hpc9E]; omega
          have hs9 : LebSteps P (pc6 + 1 + 1 + 1) hi8 mem (pc6 + 1 + 1 + 1 + 1) hi8 mem :=
            .one hpc9Lt hmem hhi8 hc9 rfl hOkT8
              (by dsimp only [lVmStep0, VM.stepSafeAux]
                  rw [← lGetSlotD_eq hOkT8 hhi8, hT8Eq, hc0Eq]
                  simp only [show ((0 : UInt64) != 0) = false by decide,
                    Bool.false_eq_true, ↓reduceIte])
          have hpre := LebSteps.trans hs0 (.trans hsCore (.trans hs6 (.trans hs7 (.trans hs8 hs9))))
          rcases hus.ovFail with h10 | ⟨ovPc, h10, hovLe, hovSub⟩
          · exact ⟨pc6 + 1 + 1 + 1 + 1, hi8, by dsimp only; omega, hpre, hsz8, hP8, hA8, hS8,
              (fun h => by cases h), hU8⟩
          · obtain ⟨hpc10Lt', hc10⟩ := lCode_at_pc hbound hslice h10 hpc10E
            have hs10 : LebSteps P (pc6 + 1 + 1 + 1 + 1) hi8 mem ovPc.toUSize hi8 mem :=
              .one hpc10Lt' hmem hhi8 hc10 rfl trivial rfl
            exact ⟨ovPc.toUSize, hi8, by dsimp only; rw [UInt32.toNat_toUSize]; omega,
              .trans hpre hs10, hsz8, hP8, hA8, hS8, (fun h => by cases h), hU8⟩

private theorem rot_cont_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {d : Leb128KernelDesc} {loopDoneOff : Nat}
    {mem : ByteArray} (hwf : Prog.wf P = true)
    (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn) (hmem : mem.size < USize.size)
    (hvp : LebValProps fn.numSlots.toNat liveIn d)
    (hrs : RotStruct fn.entry.toNat slice d loopDoneOff) :
    ∀ (rem : Nat) (pc : USize) (hi : ByteArray) (r : Leb128Result),
      fn.numSlots.toNat * 8 ≤ hi.size → hi.size < USize.size →
      pc.toNat = fn.entry.toNat + (d.contOff + 3) →
      scanLeb128Cont mem (lGetSlotD hi d.sPtr) (lGetSlotD hi d.sEnd)
        (lGetSlotD hi d.sAcc) (lGetSlotD hi d.sSh) d.maxShift d.ptrCmpGe rem = some r →
      ∃ pcEnd hiEnd,
        pcEnd.toNat = fn.entry.toNat +
          (match r.exit with | .done => loopDoneOff | .fail => d.failOff) ∧
        LebSteps P pc hi mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
        lGetSlotD hiEnd d.sPtr = r.ptr ∧
        lGetSlotD hiEnd d.sAcc = r.acc ∧
        lGetSlotD hiEnd d.sSh = r.sh ∧
        (r.exit = .done → lGetSlotD hiEnd d.sByte = r.lastByte.toUInt64) ∧
        (∀ s, LebUntouched d s → lGetSlotD hiEnd s = lGetSlotD hi s) := by
  have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h; exact False.elim (lScanLeb128Cont_zero h)
  | succ rem' ih =>
    intro pc hi r hns hhi hpc hscan
    rw [scanLeb128Cont_succ] at hscan
    -- Step 0: ptrEndBranch at contOff + 3
    obtain ⟨pc4, hpc4, hsEnd⟩ := exec_ptrEndBranch hwf hbound hslice hns hhi hmem hrs.endBr
      hvp.ptrLt hvp.endLt hpc (by have := hrs.contEndLt; omega)
    by_cases hend : leb128AtEnd d.ptrCmpGe (lGetSlotD hi d.sPtr) (lGetSlotD hi d.sEnd) = true
    · simp only [hend, ↓reduceIte, Option.some.injEq] at hscan hpc4
      subst hscan
      exact ⟨pc4, hi, hpc4, hsEnd, rfl, rfl, rfl, rfl, (fun h => by cases h), fun _ _ => rfl⟩
    · simp only [hend, Bool.false_eq_true, ↓reduceIte] at hscan hpc4
      split at hscan; rotate_left; cases hscan
      rename_i hptrIn
      -- Step 1: jmp backPc at contOff + 4
      obtain ⟨backPc, hjmp, hble, hbsub⟩ := hrs.jmpBack
      obtain ⟨hpc4Lt, hcJmp⟩ := lCode_at_pc hbound hslice hjmp hpc4
      have hsJmp : LebSteps P pc4 hi mem backPc.toUSize hi mem :=
        .one hpc4Lt hmem hhi hcJmp rfl trivial rfl
      -- Steps 2..6: LEB128 core at hdr
      have hldr : d.headerOff + 5 < slice.size := by
        have h1 := hrs.loopDoneLt; have h2 := hrs.loopDoneEq; omega
      obtain ⟨pc5, hi5, hpc5, hsCore, hsz5, hP5, hA5, hS5, hE5, hB5, hU5⟩ :=
        exec_leb128Core (pc := backPc.toUSize) hwf hbound hslice hns hhi hmem hvp hrs.core
          (by rw [UInt32.toNat_toUSize]; omega) hldr hptrIn
      have hhi5 : hi5.size < USize.size := hsz5 ▸ hhi
      have hns5 : fn.numSlots.toNat * 8 ≤ hi5.size := hsz5.symm ▸ hns
      -- Step 7: jtst sByte 0x80 contPc at hdr + 5
      obtain ⟨contPc, hjt, hcle, hcsub⟩ := hrs.jtst
      obtain ⟨hpc5Lt, hc5⟩ := lCode_at_pc hbound hslice hjt hpc5
      have hOkB5 := lSlotOk_of_lt hns5 hvp.byteLt
      have hbit80 : ((Frame.get hi5 d.sByte hOkB5 hhi5 &&& 0x80) == 0) =
          (((mem[(lGetSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) := by
        rw [← lGetSlotD_eq hOkB5 hhi5, hB5]; exact u8_and_eq_zero_iff_u64 _ 0x80
      by_cases hb80 : (((mem[(lGetSlotD hi d.sPtr).toNat]'hptrIn) &&& 0x80) == 0) = true
      · simp only [hb80, ↓reduceIte, Option.some.injEq] at hscan; subst hscan
        have hpc6E : (pc5 + 1).toNat = fn.entry.toNat + loopDoneOff := by
          rw [lPc_add1_toNat hwf (by have := hrs.loopDoneLt; have := hrs.loopDoneEq; omega),
            hpc5, hrs.loopDoneEq]; omega
        have hs5 : LebSteps P pc5 hi5 mem (pc5 + 1) hi5 mem :=
          .one hpc5Lt hmem hhi5 hc5 rfl hOkB5
            (by dsimp only [lVmStep0, VM.stepSafeAux]
                have hne : ((Frame.get hi5 d.sByte hOkB5 hhi5 &&& 0x80) != 0) = false := by
                  simp [bne, hbit80, hb80]
                simp [hne])
        exact ⟨pc5 + 1, hi5, hpc6E, .trans hsEnd (.trans hsJmp (.trans hsCore hs5)),
          hsz5, hP5, hA5, hS5, (fun _ => hB5), hU5⟩
      · simp only [hb80, Bool.false_eq_true, ↓reduceIte] at hscan
        have hs5 : LebSteps P pc5 hi5 mem contPc.toUSize hi5 mem :=
          .one hpc5Lt hmem hhi5 hc5 rfl hOkB5
            (by dsimp only [lVmStep0, VM.stepSafeAux]
                have hne : ((Frame.get hi5 d.sByte hOkB5 hhi5 &&& 0x80) != 0) = true := by
                  simp [bne, hbit80, Bool.eq_false_iff.mpr hb80]
                simp [hne])
        have hpcC0 : contPc.toUSize.toNat = fn.entry.toNat + d.contOff := by
          rw [UInt32.toNat_toUSize]; omega
        have hpcC1 : (contPc.toUSize + 1).toNat = fn.entry.toNat + (d.contOff + 1) := by
          rw [lPc_add1_toNat hwf (by have := hrs.contEndLt; omega), hpcC0]; omega
        have hpcC2 : (contPc.toUSize + 1 + 1).toNat = fn.entry.toNat + (d.contOff + 2) := by
          rw [lPc_add1_toNat hwf (by have := hrs.contEndLt; omega), hpcC1]; omega
        -- Continuation block: addI sSh sSh 7; cmpI 2 sTmp sSh maxShift 0; jeqI sTmp 0 failPc0
        obtain ⟨hpcC0Lt, hcC0⟩ := lCode_at_pc hbound hslice hrs.addSh hpcC0
        obtain ⟨hpcC1Lt, hcC1⟩ := lCode_at_pc hbound hslice hrs.cmpSh hpcC1
        obtain ⟨failPc0, hjeqF, hfle, hfsub⟩ := hrs.jeqFail
        obtain ⟨hpcC2Lt, hcC2⟩ := lCode_at_pc hbound hslice hjeqF hpcC2
        have hOkS5 := lSlotOk_of_lt hns5 hvp.shLt
        let sh1 := lGetSlotD hi d.sSh + 7
        obtain ⟨hi6, hhi6Eq, hsz6', hg6⟩ := lSet_opaque (v := sh1) hOkS5 hhi5
        have hsz6 : hi6.size = hi.size := hsz6'.trans hsz5
        have hhi6 : hi6.size < USize.size := hsz6 ▸ hhi
        have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := hsz6.symm ▸ hns
        have hsC0 : LebSteps P contPc.toUSize hi5 mem (contPc.toUSize + 1) hi6 mem :=
          .one hpcC0Lt hmem hhi5 hcC0 rfl ⟨hOkS5, hOkS5⟩
            (by dsimp only [lVmStep0, VM.stepSafeAux, sh1]
                rw [← lGetSlotD_eq hOkS5 hhi5, hS5, lU64_and_all1, hhi6Eq])
        have hOkT6 := lSlotOk_of_lt hns6 hvp.tmpLt
        have hOkS6 := lSlotOk_of_lt hns6 hvp.shLt
        have hS6Eq : lGetSlotD hi6 d.sSh = sh1 := by rw [hg6, lIte_eq]
        let cVal := (decide (sh1 < d.maxShift)).toUInt64
        obtain ⟨hi7, hhi7Eq, hsz7', hg7⟩ := lSet_opaque (v := cVal) hOkT6 hhi6
        have hsz7 : hi7.size = hi.size := hsz7'.trans hsz6
        have hhi7 : hi7.size < USize.size := hsz7 ▸ hhi
        have hns7 : fn.numSlots.toNat * 8 ≤ hi7.size := hsz7.symm ▸ hns
        have hsC1 : LebSteps P (contPc.toUSize + 1) hi6 mem (contPc.toUSize + 1 + 1) hi7 mem :=
          .one hpcC1Lt hmem hhi6 hcC1 rfl ⟨hOkT6, hOkS6⟩
            (by dsimp only [lVmStep0, VM.stepSafeAux, cVal]
                rw [← lGetSlotD_eq hOkS6 hhi6, hS6Eq, lVmEvalCmp_ult, hhi7Eq])
        have hOkT7 := lSlotOk_of_lt hns7 hvp.tmpLt
        have hT7Eq : lGetSlotD hi7 d.sTmp = cVal := by rw [hg7, lIte_eq]
        have hP7 : lGetSlotD hi7 d.sPtr = lGetSlotD hi d.sPtr + 1 := by
          rw [hg7, lIte_ne hvp.tmpPtr.symm, hg6, lIte_ne hvp.ptrSh, hP5]
        have hE7 : lGetSlotD hi7 d.sEnd = lGetSlotD hi d.sEnd := by
          rw [hg7, lIte_ne hvp.tmpEnd.symm, hg6, lIte_ne hvp.endSh, hE5]
        have hA7 : lGetSlotD hi7 d.sAcc =
            lGetSlotD hi d.sAcc |||
              (((mem[(lGetSlotD hi d.sPtr).toNat]'hptrIn).toUInt64 &&& 0x7f) <<<
                lGetSlotD hi d.sSh) := by
          rw [hg7, lIte_ne hvp.tmpAcc.symm, hg6, lIte_ne hvp.accSh, hA5]
        have hS7 : lGetSlotD hi7 d.sSh = sh1 := by rw [hg7, lIte_ne hvp.tmpSh.symm, hS6Eq]
        have hU7 : ∀ s, LebUntouched d s → lGetSlotD hi7 s = lGetSlotD hi s := by
          intro s hu; rw [hg7, lIte_ne hu.2.2.2.2.2, hg6, lIte_ne hu.2.2.1, hU5 s hu]
        have hpre :=
          LebSteps.trans hsEnd (.trans hsJmp (.trans hsCore (.trans hs5 (.trans hsC0 hsC1))))
        by_cases hltMax : lGetSlotD hi d.sSh + 7 < d.maxShift
        · simp only [hltMax, ↓reduceIte] at hscan
          have hc1Eq : cVal = 1 := by simp only [cVal, sh1, hltMax, decide_true]; decide
          have hpcC3 : (contPc.toUSize + 1 + 1 + 1).toNat = fn.entry.toNat + (d.contOff + 3) := by
            rw [lPc_add1_toNat hwf (by have := hrs.contEndLt; omega), hpcC2]; omega
          have hsC2 : LebSteps P (contPc.toUSize + 1 + 1) hi7 mem
              (contPc.toUSize + 1 + 1 + 1) hi7 mem :=
            .one hpcC2Lt hmem hhi7 hcC2 rfl hOkT7
              (by dsimp only [lVmStep0, VM.stepSafeAux]
                  rw [← lGetSlotD_eq hOkT7 hhi7, hT7Eq, hc1Eq]
                  simp only [show ((1 : UInt64) == 0) = false by decide,
                    Bool.false_eq_true, ↓reduceIte])
          have hscan' : scanLeb128Cont mem (lGetSlotD hi7 d.sPtr) (lGetSlotD hi7 d.sEnd)
              (lGetSlotD hi7 d.sAcc) (lGetSlotD hi7 d.sSh) d.maxShift d.ptrCmpGe rem' = some r := by
            rw [hP7, hE7, hA7, hS7]; exact hscan
          obtain ⟨pcEnd, hiEnd, hpcE, hsRest, hszE, hPE, hAE, hSE, hBE, hUE⟩ :=
            ih (contPc.toUSize + 1 + 1 + 1) hi7 r hns7 hhi7 hpcC3 hscan'
          exact ⟨pcEnd, hiEnd, hpcE, .trans hpre (.trans hsC2 hsRest),
            hszE.trans hsz7, hPE, hAE, hSE, hBE, fun s hu => (hUE s hu).trans (hU7 s hu)⟩
        · simp only [hltMax, ↓reduceIte, Option.some.injEq] at hscan; subst hscan
          have hc0Eq : cVal = 0 := by simp only [cVal, sh1, hltMax, decide_false]; decide
          have hsC2 : LebSteps P (contPc.toUSize + 1 + 1) hi7 mem failPc0.toUSize hi7 mem :=
            .one hpcC2Lt hmem hhi7 hcC2 rfl hOkT7
              (by dsimp only [lVmStep0, VM.stepSafeAux]
                  rw [← lGetSlotD_eq hOkT7 hhi7, hT7Eq, hc0Eq]
                  simp only [beq_self_eq_true, ↓reduceIte])
          exact ⟨failPc0.toUSize, hi7, by dsimp only; rw [UInt32.toNat_toUSize]; omega,
            .trans hpre hsC2, hsz7, hP7, hA7, hS7, (fun h => by cases h), hU7⟩

/-! ## 4. Recognizer Unpacking & Main Soundness Theorems -/

private theorem matchLeb128LoopAt_cases {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {hdr : Nat} {d : Leb128KernelDesc}
    (hchk : matchLeb128LoopAt fn slice liveIn hdr = some d) :
    d.zeroInit = false ∧ d.headerOff = hdr ∧ LebValProps fn.numSlots.toNat liveIn d ∧
    ∃ loopDoneOff,
      (d.isRotated = false ∧ UnrotStruct fn.entry.toNat slice d loopDoneOff) ∨
      (d.isRotated = true ∧ RotStruct fn.entry.toNat slice d loopDoneOff) := by
  have unpackUnrot : matchLeb128UnrotAt fn slice liveIn hdr = some d →
      d.zeroInit = false ∧ d.headerOff = hdr ∧ LebValProps fn.numSlots.toNat liveIn d ∧
      ∃ loopDoneOff, d.isRotated = false ∧ UnrotStruct fn.entry.toNat slice d loopDoneOff := by
    intro hm
    unfold_op at hm
    cases h0 : slice[hdr]? with
    | none => rw [h0] at hm; exact opt_none_ne_some hm
    | some ins0 =>
    rw [h0] at hm; unfold_op at hm
    cases hend : matchPtrEndBranch? fn.entry.toNat slice.size ins0 with
    | none => rw [hend] at hm; exact opt_none_ne_some hm
    | some pEnd =>
    rcases pEnd with ⟨sPtr, sEnd, ptrCmpGe, failOff⟩
    rw [hend] at hm; unfold_op at hm
    have hfailLt : failOff < slice.size := matchPtrEndBranch?_lt hend
    cases hcore : matchLeb128Core? slice (hdr + 1) with
    | none => rw [hcore] at hm; exact opt_none_ne_some hm
    | some pCore =>
    rcases pCore with ⟨sPtr', sAcc, sSh, sByte, sLo⟩
    rw [hcore] at hm; unfold_op at hm
    by_cases hpeq : (sPtr' != sPtr) = true
    · split at hm <;> first | exact opt_none_ne_some hm | exact absurd hpeq ‹_›
    split at hm; · exact absurd ‹_› hpeq
    have hsP : sPtr' = sPtr := by simpa [bne] using hpeq
    subst sPtr'
    unp_slot slice[hdr + 6]? as FU6 at hm
    rcases h6 : slice[hdr + 6]? with _ | i6 <;> rw [h6] at hm; · exact opt_none_ne_some hm
    let PU6 : Instr → Prop := fun x => ∃ sB' imm6 donePc, x = .jntst sB' imm6 donePc
    by_cases hi6 : PU6 i6; rotate_left
    · have hok := opt_eq_some_isSome hm; clear hm h6
      exfalso; cases i6 <;> first | exact hi6 ⟨_, _, _, rfl⟩ | exact bool_false_ne_true hok
    rcases hi6 with ⟨sB', imm6, donePc, rfl⟩; clear PU6; unp_g imm6 hm; unfold_op at hm; clear FU6
    unp_slot slice[hdr + 7]? as FU7 at hm
    rcases h7 : slice[hdr + 7]? with _ | i7 <;> rw [h7] at hm; · exact opt_none_ne_some hm
    let PU7 : Instr → Prop := fun x => ∃ sSh1 sSh2 imm7 m7, x = .addI sSh1 sSh2 imm7 m7
    by_cases hi7 : PU7 i7; rotate_left
    · have hok := opt_eq_some_isSome hm; clear hm h7
      exfalso; cases i7 <;> first | exact hi7 ⟨_, _, _, _, rfl⟩ | exact bool_false_ne_true hok
    rcases hi7 with ⟨sSh1, sSh2, imm7, m7, rfl⟩; clear PU7
    unp_g imm7 hm; unp_g m7 hm; unfold_op at hm; clear FU7
    unp_slot slice[hdr + 8]? as FU8 at hm
    rcases h8 : slice[hdr + 8]? with _ | i8 <;> rw [h8] at hm; · exact opt_none_ne_some hm
    let PU8 : Instr → Prop := fun x =>
      ∃ cc8 sTmp sSh3 maxShift sh8, x = .cmpI cc8 sTmp sSh3 maxShift sh8
    by_cases hi8 : PU8 i8; rotate_left
    · have hok := opt_eq_some_isSome hm; clear hm h8
      exfalso; cases i8 <;> first | exact hi8 ⟨_, _, _, _, _, rfl⟩ | exact bool_false_ne_true hok
    rcases hi8 with ⟨cc8, sTmp, sSh3, maxShift, sh8, rfl⟩; clear PU8; unp_g cc8 hm; unp_g sh8 hm
    unfold_op at hm; clear FU8
    unp_slot slice[hdr + 9]? as FU9 at hm
    rcases h9 : slice[hdr + 9]? with _ | i9 <;> rw [h9] at hm; · exact opt_none_ne_some hm
    let PU9 : Instr → Prop := fun x => ∃ sTmp' backPc, x = .jnz sTmp' backPc
    by_cases hi9 : PU9 i9; rotate_left
    · have hok := opt_eq_some_isSome hm; clear hm h9
      exfalso; cases i9 <;> first | exact hi9 ⟨_, _, rfl⟩ | exact bool_false_ne_true hok
    rcases hi9 with ⟨sTmp', backPc, rfl⟩; clear PU9
    unfold_op at hm; clear FU9; try dsimp only at hm
    obtain ⟨hc1, hm⟩ := ite_eq_some_elim hm; try dsimp only at hm
    obtain ⟨hc2, hm⟩ := ite_eq_some_elim hm; try dsimp only at hm
    obtain ⟨rfl, hvp⟩ := validateLeb128Desc_props hm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1 hc2
    obtain ⟨⟨⟨⟨⟨⟨⟨eB, eS1⟩, eS2⟩, eS3⟩, eT⟩, hdle⟩, hble⟩, hbsub⟩ := hc1
    subst sB' sSh1 sSh2 sSh3 sTmp'
    obtain ⟨hdoneLt, hov⟩ := hc2
    have hhdr9 : hdr + 9 < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at h9
    have hovP : hdr + 10 = failOff ∨
        ∃ ovPc, slice[hdr + 10]? = some (.jmp ovPc) ∧
          fn.entry.toNat ≤ ovPc.toNat ∧ ovPc.toNat - fn.entry.toNat = failOff := by
      by_cases h10 : hdr + 10 = failOff
      · exact Or.inl h10
      · right
        split at hov; · exact absurd ‹_› h10
        rcases h10s : slice[hdr + 10]? with _ | i10 <;> rw [h10s] at hov
        · cases hov
        cases i10 <;> try (cases hov; done)
        rename_i ovPc
        change (decide (fn.entry.toNat ≤ ovPc.toNat) &&
          (ovPc.toNat - fn.entry.toNat == failOff)) = true at hov
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hov
        exact ⟨ovPc, rfl, hov.1, hov.2⟩
    have htailOk :
        ((match matchSleb128Tail? fn.entry.toNat slice (donePc.toNat - fn.entry.toNat)
              sAcc sSh sByte sLo sTmp with
          | some dOff =>
            match validateLeb128Desc fn.numSlots.toNat liveIn
                { sPtr := sPtr, sEnd := sEnd, sAcc := sAcc, sSh := sSh, sByte := sByte, sLo := sLo,
                  sTmp := sTmp, maxShift := maxShift, ptrCmpGe := ptrCmpGe, isRotated := false,
                  signExt := true, headerOff := hdr, contOff := hdr + 7, doneOff := dOff,
                  failOff := failOff } with
            | some _ => (true, dOff) | none => (false, donePc.toNat - fn.entry.toNat)
          | none => (false, donePc.toNat - fn.entry.toNat)).1 = false ∧
         (match matchSleb128Tail? fn.entry.toNat slice (donePc.toNat - fn.entry.toNat)
              sAcc sSh sByte sLo sTmp with
          | some dOff =>
            match validateLeb128Desc fn.numSlots.toNat liveIn
                { sPtr := sPtr, sEnd := sEnd, sAcc := sAcc, sSh := sSh, sByte := sByte, sLo := sLo,
                  sTmp := sTmp, maxShift := maxShift, ptrCmpGe := ptrCmpGe, isRotated := false,
                  signExt := true, headerOff := hdr, contOff := hdr + 7, doneOff := dOff,
                  failOff := failOff } with
            | some _ => (true, dOff) | none => (false, donePc.toNat - fn.entry.toNat)
          | none => (false, donePc.toNat - fn.entry.toNat)).2 = donePc.toNat - fn.entry.toNat) ∨
        ((match matchSleb128Tail? fn.entry.toNat slice (donePc.toNat - fn.entry.toNat)
              sAcc sSh sByte sLo sTmp with
          | some dOff =>
            match validateLeb128Desc fn.numSlots.toNat liveIn
                { sPtr := sPtr, sEnd := sEnd, sAcc := sAcc, sSh := sSh, sByte := sByte, sLo := sLo,
                  sTmp := sTmp, maxShift := maxShift, ptrCmpGe := ptrCmpGe, isRotated := false,
                  signExt := true, headerOff := hdr, contOff := hdr + 7, doneOff := dOff,
                  failOff := failOff } with
            | some _ => (true, dOff) | none => (false, donePc.toNat - fn.entry.toNat)
          | none => (false, donePc.toNat - fn.entry.toNat)).1 = true ∧
         matchSleb128Tail? fn.entry.toNat slice (donePc.toNat - fn.entry.toNat)
            sAcc sSh sByte sLo sTmp =
          some (match matchSleb128Tail? fn.entry.toNat slice (donePc.toNat - fn.entry.toNat)
              sAcc sSh sByte sLo sTmp with
          | some dOff =>
            match validateLeb128Desc fn.numSlots.toNat liveIn
                { sPtr := sPtr, sEnd := sEnd, sAcc := sAcc, sSh := sSh, sByte := sByte, sLo := sLo,
                  sTmp := sTmp, maxShift := maxShift, ptrCmpGe := ptrCmpGe, isRotated := false,
                  signExt := true, headerOff := hdr, contOff := hdr + 7, doneOff := dOff,
                  failOff := failOff } with
            | some _ => (true, dOff) | none => (false, donePc.toNat - fn.entry.toNat)
          | none => (false, donePc.toNat - fn.entry.toNat)).2) := by
      cases ht : matchSleb128Tail? fn.entry.toNat slice (donePc.toNat - fn.entry.toNat)
          sAcc sSh sByte sLo sTmp with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some dOff =>
        dsimp only
        generalize hval : validateLeb128Desc fn.numSlots.toNat liveIn _ = v
        cases v with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some _ => exact Or.inr ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, hvp, donePc.toNat - fn.entry.toNat, rfl,
      ⟨⟨ins0, h0, hend⟩, hcore, ⟨donePc, h6, hdle, rfl⟩, h7, h8, ⟨backPc, h9, hble, hbsub⟩,
        hovP, hdoneLt, hfailLt, hhdr9, htailOk⟩⟩
  have unpackRot : matchLeb128RotAt fn slice liveIn hdr = some d →
      d.zeroInit = false ∧ d.headerOff = hdr ∧ LebValProps fn.numSlots.toNat liveIn d ∧
      ∃ loopDoneOff, d.isRotated = true ∧ RotStruct fn.entry.toNat slice d loopDoneOff := by
    intro hm
    unfold_op at hm
    cases hcore : matchLeb128Core? slice hdr with
    | none => rw [hcore] at hm; exact opt_none_ne_some hm
    | some pCore =>
    rcases pCore with ⟨sPtr, sAcc, sSh, sByte, sLo⟩
    rw [hcore] at hm; unfold_op at hm
    unp_slot slice[hdr + 5]? as FR5 at hm
    rcases h5 : slice[hdr + 5]? with _ | i5 <;> rw [h5] at hm; · exact opt_none_ne_some hm
    let PR5 : Instr → Prop := fun x => ∃ sB' imm5 contPc, x = .jtst sB' imm5 contPc
    by_cases hi5 : PR5 i5; rotate_left
    · have hok := opt_eq_some_isSome hm; clear hm h5
      exfalso; cases i5 <;> first | exact hi5 ⟨_, _, _, rfl⟩ | exact bool_false_ne_true hok
    rcases hi5 with ⟨sB', imm5, contPc, rfl⟩; clear PR5; unp_g imm5 hm; unfold_op at hm; clear FR5
    have ⟨hc1, hm1⟩ := ite_eq_some_elim hm; clear hm; unfold_op at hm1
    have ⟨hc2, hm⟩ := ite_eq_some_elim hm1; clear hm1
    unp_slot slice[contPc.toNat - fn.entry.toNat]? as FRC0 at hm
    rcases hc0 : slice[contPc.toNat - fn.entry.toNat]? with _ | ic0 <;> rw [hc0] at hm
    · exact opt_none_ne_some hm
    let PC0 : Instr → Prop := fun x => ∃ sSh1 sSh2 immC0 mC0, x = .addI sSh1 sSh2 immC0 mC0
    by_cases hic0 : PC0 ic0; rotate_left
    · have hok := opt_eq_some_isSome hm; clear hm hc0
      exfalso; cases ic0 <;> first | exact hic0 ⟨_, _, _, _, rfl⟩ | exact bool_false_ne_true hok
    rcases hic0 with ⟨sSh1, sSh2, iC0, mC0, rfl⟩; clear PC0
    unp_g iC0 hm; unp_g mC0 hm; unfold_op at hm; clear FRC0
    unp_slot slice[contPc.toNat - fn.entry.toNat + 1]? as FRC1 at hm
    rcases hc1' : slice[contPc.toNat - fn.entry.toNat + 1]? with _ | ic1 <;> rw [hc1'] at hm
    · exact opt_none_ne_some hm
    let PC1 : Instr → Prop := fun x =>
      ∃ ccC1 sTmp sSh3 maxShift shC1, x = .cmpI ccC1 sTmp sSh3 maxShift shC1
    by_cases hic1 : PC1 ic1; rotate_left
    · have hok := opt_eq_some_isSome hm; clear hm hc1'
      exfalso; cases ic1 <;> first | exact hic1 ⟨_, _, _, _, _, rfl⟩ | exact bool_false_ne_true hok
    rcases hic1 with ⟨ccC1, sTmp, sSh3, maxShift, shC1, rfl⟩; clear PC1
    unp_g ccC1 hm; unp_g shC1 hm; unfold_op at hm; clear FRC1
    unp_slot slice[contPc.toNat - fn.entry.toNat + 2]? as FRC2 at hm
    rcases hc2' : slice[contPc.toNat - fn.entry.toNat + 2]? with _ | ic2 <;> rw [hc2'] at hm
    · exact opt_none_ne_some hm
    let PC2 : Instr → Prop := fun x => ∃ sTmp' immC2 failPc0, x = .jeqI sTmp' immC2 failPc0
    by_cases hic2 : PC2 ic2; rotate_left
    · have hok := opt_eq_some_isSome hm; clear hm hc2'
      exfalso; cases ic2 <;> first | exact hic2 ⟨_, _, _, rfl⟩ | exact bool_false_ne_true hok
    rcases hic2 with ⟨sTmp', iC2, failPc0, rfl⟩; clear PC2
    unp_g iC2 hm; unfold_op at hm; clear FRC2
    unp_slot slice[contPc.toNat - fn.entry.toNat + 3]? as FRC3 at hm
    rcases hc3' : slice[contPc.toNat - fn.entry.toNat + 3]? with _ | ic3 <;> rw [hc3'] at hm
    · exact opt_none_ne_some hm
    unfold_op at hm; clear FRC3
    unp_slot slice[contPc.toNat - fn.entry.toNat + 4]? as FRC4 at hm
    rcases hc4' : slice[contPc.toNat - fn.entry.toNat + 4]? with _ | ic4 <;> rw [hc4'] at hm
    · exact opt_none_ne_some hm
    let PC4 : Instr → Prop := fun x => ∃ backPc, x = .jmp backPc
    by_cases hic4 : PC4 ic4; rotate_left
    · have hok := opt_eq_some_isSome hm; clear hm hc4'
      exfalso; cases ic4 <;> first | exact hic4 ⟨_, rfl⟩ | exact bool_false_ne_true hok
    rcases hic4 with ⟨backPc, rfl⟩; clear PC4; unfold_op at hm; clear FRC4; try dsimp only at hm
    cases hend : matchPtrEndBranch? fn.entry.toNat slice.size ic3 with
    | none => try rw [hend] at hm; exact opt_none_ne_some hm
    | some pEnd =>
    rcases pEnd with ⟨sPtr', sEnd, ptrCmpGe, failOff⟩
    try rw [hend] at hm; dsimp only at hm
    obtain ⟨hc3, hm⟩ := ite_eq_some_elim hm; try dsimp only at hm
    obtain ⟨rfl, hvp⟩ := validateLeb128Desc_props hm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1 hc2 hc3
    obtain ⟨eB, hcle⟩ := hc1
    obtain ⟨_, hldLt⟩ := hc2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨eS1, eS2⟩, eS3⟩, eT⟩, eP⟩, hfle⟩, hfsub⟩, hble⟩, hbsub⟩ := hc3
    subst sB' sSh1 sSh2 sSh3 sTmp' sPtr'
    have hcont4 : contPc.toNat - fn.entry.toNat + 4 < slice.size :=
      Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at hc4'
    have htailOk :
        ((match matchSleb128Tail? fn.entry.toNat slice (hdr + 6) sAcc sSh sByte sLo sTmp with
          | some dOff =>
            match validateLeb128Desc fn.numSlots.toNat liveIn
                { sPtr := sPtr, sEnd := sEnd, sAcc := sAcc, sSh := sSh, sByte := sByte, sLo := sLo,
                  sTmp := sTmp, maxShift := maxShift, ptrCmpGe := ptrCmpGe, isRotated := true,
                  signExt := true, headerOff := hdr, contOff := contPc.toNat - fn.entry.toNat,
                  doneOff := dOff, failOff := failOff } with
            | some _ => (true, dOff) | none => (false, hdr + 6)
          | none => (false, hdr + 6)).1 = false ∧
         (match matchSleb128Tail? fn.entry.toNat slice (hdr + 6) sAcc sSh sByte sLo sTmp with
          | some dOff =>
            match validateLeb128Desc fn.numSlots.toNat liveIn
                { sPtr := sPtr, sEnd := sEnd, sAcc := sAcc, sSh := sSh, sByte := sByte, sLo := sLo,
                  sTmp := sTmp, maxShift := maxShift, ptrCmpGe := ptrCmpGe, isRotated := true,
                  signExt := true, headerOff := hdr, contOff := contPc.toNat - fn.entry.toNat,
                  doneOff := dOff, failOff := failOff } with
            | some _ => (true, dOff) | none => (false, hdr + 6)
          | none => (false, hdr + 6)).2 = hdr + 6) ∨
        ((match matchSleb128Tail? fn.entry.toNat slice (hdr + 6) sAcc sSh sByte sLo sTmp with
          | some dOff =>
            match validateLeb128Desc fn.numSlots.toNat liveIn
                { sPtr := sPtr, sEnd := sEnd, sAcc := sAcc, sSh := sSh, sByte := sByte, sLo := sLo,
                  sTmp := sTmp, maxShift := maxShift, ptrCmpGe := ptrCmpGe, isRotated := true,
                  signExt := true, headerOff := hdr, contOff := contPc.toNat - fn.entry.toNat,
                  doneOff := dOff, failOff := failOff } with
            | some _ => (true, dOff) | none => (false, hdr + 6)
          | none => (false, hdr + 6)).1 = true ∧
         matchSleb128Tail? fn.entry.toNat slice (hdr + 6) sAcc sSh sByte sLo sTmp =
          some (match matchSleb128Tail? fn.entry.toNat slice (hdr + 6) sAcc sSh sByte sLo sTmp with
          | some dOff =>
            match validateLeb128Desc fn.numSlots.toNat liveIn
                { sPtr := sPtr, sEnd := sEnd, sAcc := sAcc, sSh := sSh, sByte := sByte, sLo := sLo,
                  sTmp := sTmp, maxShift := maxShift, ptrCmpGe := ptrCmpGe, isRotated := true,
                  signExt := true, headerOff := hdr, contOff := contPc.toNat - fn.entry.toNat,
                  doneOff := dOff, failOff := failOff } with
            | some _ => (true, dOff) | none => (false, hdr + 6)
          | none => (false, hdr + 6)).2) := by
      cases ht : matchSleb128Tail? fn.entry.toNat slice (hdr + 6) sAcc sSh sByte sLo sTmp with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some dOff =>
        dsimp only
        generalize hval : validateLeb128Desc fn.numSlots.toNat liveIn _ = v
        cases v with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some _ => exact Or.inr ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, hvp, hdr + 6, rfl,
      ⟨hcore, ⟨contPc, h5, hcle, rfl⟩, rfl, hldLt, hc0, hc1', ⟨failPc0, hc2', hfle, hfsub⟩,
        ⟨ic3, hc3', hend⟩, ⟨backPc, hc4', hble, hbsub⟩, hcont4, htailOk⟩⟩
  unfold_op at hchk
  cases hu : matchLeb128UnrotAt fn slice liveIn hdr with
  | some d1 =>
    rw [hu] at hchk; unfold_op at hchk; injection hchk with he; subst he
    obtain ⟨h0, h1, h2, ld, h3, h4⟩ := unpackUnrot hu
    exact ⟨h0, h1, h2, ld, Or.inl ⟨h3, h4⟩⟩
  | none =>
    rw [hu] at hchk; unfold_op at hchk
    obtain ⟨h0, h1, h2, ld, h3, h4⟩ := unpackRot hchk
    exact ⟨h0, h1, h2, ld, Or.inr ⟨h3, h4⟩⟩

private theorem exec_leb128ZeroPrologue {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {s1 s2 : Slot} {d0 : Leb128KernelDesc}
    {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size) (hvp : LebValProps fn.numSlots.toNat liveIn d0)
    (h0 : slice[hdr]? = some (.movI s1 0)) (h1 : slice[hdr + 1]? = some (.movI s2 0))
    (hslots : (s1 = d0.sSh ∧ s2 = d0.sAcc) ∨ (s1 = d0.sAcc ∧ s2 = d0.sSh))
    (hnext : hdr + 2 < slice.size) (hpc : pc.toNat = fn.entry.toNat + hdr) :
    ∃ pc0 hi0, pc0.toNat = fn.entry.toNat + (hdr + 2) ∧
      LebSteps P pc hi mem pc0 hi0 mem ∧ hi0.size = hi.size ∧
      lGetSlotD hi0 d0.sAcc = 0 ∧ lGetSlotD hi0 d0.sSh = 0 ∧
      (∀ s, s ≠ d0.sAcc → s ≠ d0.sSh → lGetSlotD hi0 s = lGetSlotD hi s) := by
  have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
  have hpc1E : (pc + 1).toNat = fn.entry.toNat + (hdr + 1) := by
    rw [lPc_add1_toNat hwf (by omega), hpc]; omega
  have hpc2E : (pc + 1 + 1).toNat = fn.entry.toNat + (hdr + 2) := by
    rw [lPc_add1_toNat hwf (by omega), hpc1E]; omega
  obtain ⟨hpc0, hc0⟩ := lCode_at_pc hbound hslice h0 hpc
  obtain ⟨hpc1, hc1⟩ := lCode_at_pc hbound hslice h1 hpc1E
  have hs1Lt : s1.toNat < fn.numSlots.toNat := by
    rcases hslots with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hvp.shLt; exact hvp.accLt
  have hs2Lt : s2.toNat < fn.numSlots.toNat := by
    rcases hslots with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hvp.accLt; exact hvp.shLt
  have hOk1 := lSlotOk_of_lt hns hs1Lt
  obtain ⟨hi1, hhi1Eq, hsz1, hg1⟩ := lSet_opaque (v := 0) hOk1 hhi
  have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
  have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1.symm ▸ hns
  have hs0 : LebSteps P pc hi mem (pc + 1) hi1 mem :=
    .one hpc0 hmem hhi hc0 rfl hOk1 (by dsimp only [lVmStep0, VM.stepSafeAux]; rw [hhi1Eq])
  have hOk2 := lSlotOk_of_lt hns1 hs2Lt
  obtain ⟨hi2, hhi2Eq, hsz2', hg2⟩ := lSet_opaque (v := 0) hOk2 hhi1
  have hsz2 : hi2.size = hi.size := hsz2'.trans hsz1
  have hs1 : LebSteps P (pc + 1) hi1 mem (pc + 1 + 1) hi2 mem :=
    .one hpc1 hmem hhi1 hc1 rfl hOk2 (by dsimp only [lVmStep0, VM.stepSafeAux]; rw [hhi2Eq])
  refine ⟨pc + 1 + 1, hi2, hpc2E, .trans hs0 hs1, hsz2, ?_, ?_, ?_⟩
  · rcases hslots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hg2, lIte_eq]
    · rw [hg2, lIte_ne hvp.accSh, hg1, lIte_eq]
  · rcases hslots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hg2, lIte_ne hvp.accSh.symm, hg1, lIte_eq]
    · rw [hg2, lIte_eq]
  · intro s hA hS
    rcases hslots with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hg2, lIte_ne hA, hg1, lIte_ne hS]
    · rw [hg2, lIte_ne hS, hg1, lIte_ne hA]

private theorem execLeb128KernelHi_unpack {ns : Nat} {liveIn : Array (Array Bool)}
    {d : Leb128KernelDesc} {hi mem hi' : ByteArray}
    {exit : Leb128Exit} {hhi : hi.size < USize.size}
    (hvp : LebValProps ns liveIn d)
    (hrun : execLeb128KernelHi d hi mem hhi = some (exit, hi')) :
    mem.size < USize.size ∧ hi'.size = hi.size ∧
    ∃ r0 r,
      scanLeb128U64 mem (lGetSlotD hi d.sPtr) (lGetSlotD hi d.sEnd)
        (if d.zeroInit then 0 else lGetSlotD hi d.sAcc)
        (if d.zeroInit then 0 else lGetSlotD hi d.sSh) d.maxShift d.ptrCmpGe d.isRotated = some r0 ∧
      r = (if d.signExt then applySleb128SignExt r0 else r0) ∧
      exit = r.exit ∧
      lGetSlotD hi' d.sPtr = r.ptr ∧
      lGetSlotD hi' d.sAcc = r.acc ∧
      lGetSlotD hi' d.sSh = r.sh ∧
      (∀ s, s ≠ d.sPtr → s ≠ d.sAcc → s ≠ d.sSh → lGetSlotD hi' s = lGetSlotD hi s) := by
  rw [execLeb128KernelHi_eq_spec] at hrun
  split at hrun; rotate_left; cases hrun
  rename_i hmem
  split at hrun; rotate_left; cases hrun
  rename_i hPtr
  split at hrun; rotate_left; cases hrun
  rename_i hEnd
  split at hrun; rotate_left; cases hrun
  rename_i hAcc
  split at hrun; rotate_left; cases hrun
  rename_i hSh
  dsimp only at hrun
  have hgetP := lGetSlotD_eq hPtr hhi
  have hgetE := lGetSlotD_eq hEnd hhi
  have hgetA := lGetSlotD_eq hAcc hhi
  have hgetS := lGetSlotD_eq hSh hhi
  let acc0 := if d.zeroInit then 0 else Frame.get hi d.sAcc hAcc hhi
  let sh0 := if d.zeroInit then 0 else Frame.get hi d.sSh hSh hhi
  have hres : ∃ r0 r,
      scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
        acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated = some r0 ∧
      r = (if d.signExt then applySleb128SignExt r0 else r0) ∧
      (if d.signExt then
        scanLeb128I64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
          acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated
      else
        scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
          acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated) = some r := by
    cases hse : d.signExt with
    | false =>
      try rw [hse] at hrun
      cases hs : scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
          acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated with
      | none =>
        have hs' : scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
            (if d.zeroInit then 0 else Frame.get hi d.sAcc hAcc hhi)
            (if d.zeroInit then 0 else Frame.get hi d.sSh hSh hhi)
            d.maxShift d.ptrCmpGe d.isRotated = none := hs
        rw [if_false_eq Bool.false_ne_true, hs'] at hrun; cases hrun
      | some r0 => exact ⟨r0, r0, rfl, rfl, rfl⟩
    | true =>
      try rw [hse] at hrun
      cases hs : scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
          acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated with
      | none =>
        have hs' : scanLeb128U64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
            (if d.zeroInit then 0 else Frame.get hi d.sAcc hAcc hhi)
            (if d.zeroInit then 0 else Frame.get hi d.sSh hSh hhi)
            d.maxShift d.ptrCmpGe d.isRotated = none := hs
        rw [if_true_eq (rfl : true = true)] at hrun
        unfold scanLeb128I64 at hrun; rw [hs'] at hrun; cases hrun
      | some r0 =>
        refine ⟨r0, applySleb128SignExt r0, rfl, rfl, ?_⟩
        change scanLeb128I64 mem (Frame.get hi d.sPtr hPtr hhi) (Frame.get hi d.sEnd hEnd hhi)
          acc0 sh0 d.maxShift d.ptrCmpGe d.isRotated = some (applySleb128SignExt r0)
        unfold scanLeb128I64; rw [hs]
  obtain ⟨r0, r, hs0, hrEq, hsAll⟩ := hres
  rw [hsAll] at hrun
  simp only [Option.some.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hex, hhi'Eq⟩ := hrun
  have hsz3 : hi'.size = hi.size := by
    rw [← hhi'Eq, lFrameSet_size, lFrameSet_size, lFrameSet_size]
  subst hhi'Eq
  refine ⟨hmem, hsz3, r0, r, by rw [hgetP, hgetE, hgetA, hgetS]; exact hs0, hrEq, hex.symm,
    ?_, ?_, ?_, ?_⟩
  · rw [lGetSlotD_set_raw, lIte_ne hvp.ptrSh, lGetSlotD_set_raw, lIte_ne hvp.ptrAcc,
      lGetSlotD_set_raw, lIte_eq]
  · rw [lGetSlotD_set_raw, lIte_ne hvp.accSh, lGetSlotD_set_raw, lIte_eq]
  · rw [lGetSlotD_set_raw, lIte_eq]
  · intro s h1 h2 h3
    rw [lGetSlotD_set_raw, lIte_ne h3, lGetSlotD_set_raw, lIte_ne h2, lGetSlotD_set_raw, lIte_ne h1]

private theorem matchLeb128LoopAt_exec {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : Leb128KernelDesc}
    {loopDoneOff : Nat} {pc : USize} {hi mem : ByteArray} {r0 : Leb128Result}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hvp : LebValProps fn.numSlots.toNat liveIn desc)
    (hcases : (desc.isRotated = false ∧ UnrotStruct fn.entry.toNat slice desc loopDoneOff) ∨
      (desc.isRotated = true ∧ RotStruct fn.entry.toNat slice desc loopDoneOff))
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size)
    (hscan0 : scanLeb128U64 mem (lGetSlotD hi desc.sPtr) (lGetSlotD hi desc.sEnd)
      (lGetSlotD hi desc.sAcc) (lGetSlotD hi desc.sSh) desc.maxShift desc.ptrCmpGe
      desc.isRotated = some r0) :
    let r := if desc.signExt then applySleb128SignExt r0 else r0
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff r.exit ∧
      LebSteps P pc hi mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
      lGetSlotD hiEnd desc.sPtr = r.ptr ∧
      lGetSlotD hiEnd desc.sAcc = r.acc ∧
      lGetSlotD hiEnd desc.sSh = r.sh ∧
      (∀ s, LebUntouched desc s → lGetSlotD hiEnd s = lGetSlotD hi s) := by
  intro r
  -- Unpack loop execution to `(pcLoop, hiLoop)` at `loopDoneOff` or `failOff`
  have hloop :
      ∃ pcLoop hiLoop,
        pcLoop.toNat = fn.entry.toNat +
          (match r0.exit with | .done => loopDoneOff | .fail => desc.failOff) ∧
        LebSteps P pc hi mem pcLoop hiLoop mem ∧ hiLoop.size = hi.size ∧
        lGetSlotD hiLoop desc.sPtr = r0.ptr ∧
        lGetSlotD hiLoop desc.sAcc = r0.acc ∧
        lGetSlotD hiLoop desc.sSh = r0.sh ∧
        (r0.exit = .done → lGetSlotD hiLoop desc.sByte = r0.lastByte.toUInt64) ∧
        (∀ s, LebUntouched desc s → lGetSlotD hiLoop s = lGetSlotD hi s) := by
    rw [scanLeb128U64_eq_spec] at hscan0
    split at hscan0; rotate_left; cases hscan0
    rcases hcases with ⟨hrotF, hus⟩ | ⟨hrotT, hrs⟩
    · -- Unrotated: scanLeb128U64 is identical to scanLeb128Cont with fuel 11
      have hcont11 : scanLeb128Cont mem (lGetSlotD hi desc.sPtr) (lGetSlotD hi desc.sEnd)
          (lGetSlotD hi desc.sAcc) (lGetSlotD hi desc.sSh) desc.maxShift desc.ptrCmpGe 11 =
          some r0 := by
        rw [scanLeb128Cont_succ]
        simpa [hrotF] using hscan0
      exact unrot_cont_sound hwf hbound hslice hmem hvp hus 11 pc hi r0 hns hhi hpc hcont11
    · -- Rotated: first byte unconditionally at hdr, then contOff on bit 0x80
      simp only [hrotT, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hscan0
      split at hscan0; rotate_left; cases hscan0
      rename_i hptrIn
      have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
      obtain ⟨pc5, hi5, hpc5, hsCore, hsz5, hP5, hA5, hS5, hE5, hB5, hU5⟩ :=
        exec_leb128Core hwf hbound hslice hns hhi hmem hvp hrs.core hpc
          (by have := hrs.loopDoneLt; have := hrs.loopDoneEq; omega) hptrIn
      have hhi5 : hi5.size < USize.size := hsz5 ▸ hhi
      have hns5 : fn.numSlots.toNat * 8 ≤ hi5.size := hsz5.symm ▸ hns
      obtain ⟨contPc, hjt, hcle, hcsub⟩ := hrs.jtst
      obtain ⟨hpc5Lt, hc5⟩ := lCode_at_pc hbound hslice hjt hpc5
      have hOkB5 := lSlotOk_of_lt hns5 hvp.byteLt
      have hbit80 : ((Frame.get hi5 desc.sByte hOkB5 hhi5 &&& 0x80) == 0) =
          (((mem[(lGetSlotD hi desc.sPtr).toNat]'hptrIn) &&& 0x80) == 0) := by
        rw [← lGetSlotD_eq hOkB5 hhi5, hB5]; exact u8_and_eq_zero_iff_u64 _ 0x80
      by_cases hb80 : (((mem[(lGetSlotD hi desc.sPtr).toNat]'hptrIn) &&& 0x80) == 0) = true
      · simp only [hb80, ↓reduceIte, Option.some.injEq] at hscan0; subst hscan0
        have hpc6E : (pc5 + 1).toNat = fn.entry.toNat + loopDoneOff := by
          rw [lPc_add1_toNat hwf (by have := hrs.loopDoneLt; have := hrs.loopDoneEq; omega),
            hpc5, hrs.loopDoneEq]; omega
        have hs5 : LebSteps P pc5 hi5 mem (pc5 + 1) hi5 mem :=
          .one hpc5Lt hmem hhi5 hc5 rfl hOkB5
            (by dsimp only [lVmStep0, VM.stepSafeAux]
                have hne : ((Frame.get hi5 desc.sByte hOkB5 hhi5 &&& 0x80) != 0) = false := by
                  simp [bne, hbit80, hb80]
                simp [hne])
        exact ⟨pc5 + 1, hi5, hpc6E, .trans hsCore hs5, hsz5, hP5, hA5, hS5, (fun _ => hB5), hU5⟩
      · simp only [hb80, Bool.false_eq_true, ↓reduceIte] at hscan0
        have hs5 : LebSteps P pc5 hi5 mem contPc.toUSize hi5 mem :=
          .one hpc5Lt hmem hhi5 hc5 rfl hOkB5
            (by dsimp only [lVmStep0, VM.stepSafeAux]
                have hne : ((Frame.get hi5 desc.sByte hOkB5 hhi5 &&& 0x80) != 0) = true := by
                  simp [bne, hbit80, Bool.eq_false_iff.mpr hb80]
                simp [hne])
        have hpcC0 : contPc.toUSize.toNat = fn.entry.toNat + desc.contOff := by
          rw [UInt32.toNat_toUSize]; omega
        have hpcC1 : (contPc.toUSize + 1).toNat = fn.entry.toNat + (desc.contOff + 1) := by
          rw [lPc_add1_toNat hwf (by have := hrs.contEndLt; omega), hpcC0]; omega
        have hpcC2 : (contPc.toUSize + 1 + 1).toNat = fn.entry.toNat + (desc.contOff + 2) := by
          rw [lPc_add1_toNat hwf (by have := hrs.contEndLt; omega), hpcC1]; omega
        obtain ⟨hpcC0Lt, hcC0⟩ := lCode_at_pc hbound hslice hrs.addSh hpcC0
        obtain ⟨hpcC1Lt, hcC1⟩ := lCode_at_pc hbound hslice hrs.cmpSh hpcC1
        obtain ⟨failPc0, hjeqF, hfle, hfsub⟩ := hrs.jeqFail
        obtain ⟨hpcC2Lt, hcC2⟩ := lCode_at_pc hbound hslice hjeqF hpcC2
        have hOkS5 := lSlotOk_of_lt hns5 hvp.shLt
        let sh1 := lGetSlotD hi desc.sSh + 7
        obtain ⟨hi6, hhi6Eq, hsz6', hg6⟩ := lSet_opaque (v := sh1) hOkS5 hhi5
        have hsz6 : hi6.size = hi.size := hsz6'.trans hsz5
        have hhi6 : hi6.size < USize.size := hsz6 ▸ hhi
        have hns6 : fn.numSlots.toNat * 8 ≤ hi6.size := hsz6.symm ▸ hns
        have hsC0 : LebSteps P contPc.toUSize hi5 mem (contPc.toUSize + 1) hi6 mem :=
          .one hpcC0Lt hmem hhi5 hcC0 rfl ⟨hOkS5, hOkS5⟩
            (by dsimp only [lVmStep0, VM.stepSafeAux, sh1]
                rw [← lGetSlotD_eq hOkS5 hhi5, hS5, lU64_and_all1, hhi6Eq])
        have hOkT6 := lSlotOk_of_lt hns6 hvp.tmpLt
        have hOkS6 := lSlotOk_of_lt hns6 hvp.shLt
        have hS6Eq : lGetSlotD hi6 desc.sSh = sh1 := by rw [hg6, lIte_eq]
        let cVal := (decide (sh1 < desc.maxShift)).toUInt64
        obtain ⟨hi7, hhi7Eq, hsz7', hg7⟩ := lSet_opaque (v := cVal) hOkT6 hhi6
        have hsz7 : hi7.size = hi.size := hsz7'.trans hsz6
        have hhi7 : hi7.size < USize.size := hsz7 ▸ hhi
        have hns7 : fn.numSlots.toNat * 8 ≤ hi7.size := hsz7.symm ▸ hns
        have hsC1 : LebSteps P (contPc.toUSize + 1) hi6 mem (contPc.toUSize + 1 + 1) hi7 mem :=
          .one hpcC1Lt hmem hhi6 hcC1 rfl ⟨hOkT6, hOkS6⟩
            (by dsimp only [lVmStep0, VM.stepSafeAux, cVal]
                rw [← lGetSlotD_eq hOkS6 hhi6, hS6Eq, lVmEvalCmp_ult, hhi7Eq])
        have hOkT7 := lSlotOk_of_lt hns7 hvp.tmpLt
        have hT7Eq : lGetSlotD hi7 desc.sTmp = cVal := by rw [hg7, lIte_eq]
        have hP7 : lGetSlotD hi7 desc.sPtr = lGetSlotD hi desc.sPtr + 1 := by
          rw [hg7, lIte_ne hvp.tmpPtr.symm, hg6, lIte_ne hvp.ptrSh, hP5]
        have hE7 : lGetSlotD hi7 desc.sEnd = lGetSlotD hi desc.sEnd := by
          rw [hg7, lIte_ne hvp.tmpEnd.symm, hg6, lIte_ne hvp.endSh, hE5]
        have hA7 : lGetSlotD hi7 desc.sAcc =
            lGetSlotD hi desc.sAcc |||
              (((mem[(lGetSlotD hi desc.sPtr).toNat]'hptrIn).toUInt64 &&& 0x7f) <<<
                lGetSlotD hi desc.sSh) := by
          rw [hg7, lIte_ne hvp.tmpAcc.symm, hg6, lIte_ne hvp.accSh, hA5]
        have hS7 : lGetSlotD hi7 desc.sSh = sh1 := by rw [hg7, lIte_ne hvp.tmpSh.symm, hS6Eq]
        have hU7 : ∀ s, LebUntouched desc s → lGetSlotD hi7 s = lGetSlotD hi s := by
          intro s hu; rw [hg7, lIte_ne hu.2.2.2.2.2, hg6, lIte_ne hu.2.2.1, hU5 s hu]
        have hpre := LebSteps.trans hsCore (.trans hs5 (.trans hsC0 hsC1))
        by_cases hltMax : lGetSlotD hi desc.sSh + 7 < desc.maxShift
        · simp only [hltMax, ↓reduceIte] at hscan0
          have hc1Eq : cVal = 1 := by simp only [cVal, sh1, hltMax, decide_true]; decide
          have hpcC3 :
              (contPc.toUSize + 1 + 1 + 1).toNat = fn.entry.toNat + (desc.contOff + 3) := by
            rw [lPc_add1_toNat hwf (by have := hrs.contEndLt; omega), hpcC2]; omega
          have hsC2 : LebSteps P (contPc.toUSize + 1 + 1) hi7 mem
              (contPc.toUSize + 1 + 1 + 1) hi7 mem :=
            .one hpcC2Lt hmem hhi7 hcC2 rfl hOkT7
              (by dsimp only [lVmStep0, VM.stepSafeAux]
                  rw [← lGetSlotD_eq hOkT7 hhi7, hT7Eq, hc1Eq]
                  simp only [show ((1 : UInt64) == 0) = false by decide,
                    Bool.false_eq_true, ↓reduceIte])
          have hscan' : scanLeb128Cont mem (lGetSlotD hi7 desc.sPtr) (lGetSlotD hi7 desc.sEnd)
              (lGetSlotD hi7 desc.sAcc) (lGetSlotD hi7 desc.sSh) desc.maxShift desc.ptrCmpGe 10 =
              some r0 := by rw [hP7, hE7, hA7, hS7]; exact hscan0
          obtain ⟨pcEnd, hiEnd, hpcE, hsRest, hszE, hPE, hAE, hSE, hBE, hUE⟩ :=
            rot_cont_sound hwf hbound hslice hmem hvp hrs 10 (contPc.toUSize + 1 + 1 + 1) hi7 r0
              hns7 hhi7 hpcC3 hscan'
          exact ⟨pcEnd, hiEnd, hpcE, .trans hpre (.trans hsC2 hsRest),
            hszE.trans hsz7, hPE, hAE, hSE, hBE, fun s hu => (hUE s hu).trans (hU7 s hu)⟩
        · simp only [hltMax, ↓reduceIte, Option.some.injEq] at hscan0; subst hscan0
          have hc0Eq : cVal = 0 := by simp only [cVal, sh1, hltMax, decide_false]; decide
          have hsC2 : LebSteps P (contPc.toUSize + 1 + 1) hi7 mem failPc0.toUSize hi7 mem :=
            .one hpcC2Lt hmem hhi7 hcC2 rfl hOkT7
              (by dsimp only [lVmStep0, VM.stepSafeAux]
                  rw [← lGetSlotD_eq hOkT7 hhi7, hT7Eq, hc0Eq]
                  simp only [beq_self_eq_true, ↓reduceIte])
          exact ⟨failPc0.toUSize, hi7, by dsimp only; rw [UInt32.toNat_toUSize]; omega,
            .trans hpre hsC2, hsz7, hP7, hA7, hS7, (fun h => by cases h), hU7⟩
  obtain ⟨pcLoop, hiLoop, hpcLoop, hsLoop, hszLoop, hPL, hAL, hSL, hBL, hUL⟩ := hloop
  -- Finish optional SLEB128 tail
  have htailOk : (desc.signExt = false ∧ desc.doneOff = loopDoneOff) ∨
      (desc.signExt = true ∧
        matchSleb128Tail? fn.entry.toNat slice loopDoneOff desc.sAcc desc.sSh desc.sByte
          desc.sLo desc.sTmp = some desc.doneOff) := by
    rcases hcases with ⟨_, hus⟩ | ⟨_, hrs⟩
    · exact hus.tailOk
    · exact hrs.tailOk
  rcases htailOk with ⟨hseF, hdEq⟩ | ⟨hseT, htail⟩
  · have hrEq' : r = r0 := by simp [r, hseF]
    rw [hrEq']
    refine ⟨pcLoop, hiLoop, ?_, hsLoop, hszLoop, hPL, hAL, hSL, hUL⟩
    cases hre : r0.exit
    · rw [hre] at hpcLoop; dsimp only [Leb128KernelDesc.exitOff]; rw [hdEq]; exact hpcLoop
    · rw [hre] at hpcLoop; exact hpcLoop
  · have hrEq' : r = applySleb128SignExt r0 := by simp [r, hseT]
    rw [hrEq']
    cases hre : r0.exit with
    | fail =>
      have happF : applySleb128SignExt r0 = r0 := by
        unfold applySleb128SignExt withSlebExt
        cases r0; simp only at hre; subst hre; rfl
      rw [happF]; try rw [hre] at hpcLoop ⊢
      dsimp only [Leb128KernelDesc.exitOff] at hpcLoop ⊢
      exact ⟨pcLoop, hiLoop, hpcLoop, hsLoop, hszLoop, hPL, hAL, hSL, hUL⟩
    | done =>
      simp only [hre] at hpcLoop
      have hhiL : hiLoop.size < USize.size := hszLoop ▸ hhi
      have hnsL : fn.numSlots.toNat * 8 ≤ hiLoop.size := hszLoop.symm ▸ hns
      obtain ⟨pcEnd, hiEnd, hpcE, hsTail, hszE, hPE, hAE, hSE, hUE⟩ :=
        exec_sleb128Tail hwf hbound hslice hnsL hhiL hmem hvp htail hpcLoop (hBL hre)
      have happlyEq :
          applySleb128SignExt (Leb128Result.mk .done (lGetSlotD hiLoop desc.sPtr)
            (lGetSlotD hiLoop desc.sAcc) (lGetSlotD hiLoop desc.sSh) r0.lastByte) =
          applySleb128SignExt r0 := by
        rw [hPL, hAL, hSL]
        cases r0; simp only at hre; subst hre; rfl
      have hexDone : (applySleb128SignExt r0).exit = .done := by
        unfold applySleb128SignExt withSlebExt; rw [hre]; dsimp only
        split; · rfl
        split <;> rfl
      rw [happlyEq] at hPE hAE hSE
      exact ⟨pcEnd, hiEnd, by rw [hexDone]; exact hpcE, .trans hsLoop hsTail,
        hszE.trans hszLoop, hPE, hAE, hSE, fun s hu => (hUE s hu).trans (hUL s hu)⟩

private theorem checkLeb128KernelAt_localSteps_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : Leb128KernelDesc}
    {pc : USize} {hi mem hi' : ByteArray} {exit : Leb128Exit} {hhi : hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLeb128KernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execLeb128KernelHi desc hi mem hhi = some (exit, hi')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff exit ∧
      LebSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.exitOff exit) #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size := by
  have mkAgree : ∀ (hvp : LebValProps fn.numSlots.toNat liveIn desc)
      {r : Leb128Result} (hhi'Sz : hi'.size = hi.size)
      (hP' : lGetSlotD hi' desc.sPtr = r.ptr)
      (hA' : lGetSlotD hi' desc.sAcc = r.acc)
      (hS' : lGetSlotD hi' desc.sSh = r.sh)
      (hO' : ∀ s, s ≠ desc.sPtr → s ≠ desc.sAcc → s ≠ desc.sSh →
        lGetSlotD hi' s = lGetSlotD hi s)
      (hiEnd : ByteArray) (ex : Leb128Exit),
      hiEnd.size = hi.size →
      lGetSlotD hiEnd desc.sPtr = r.ptr →
      lGetSlotD hiEnd desc.sAcc = r.acc →
      lGetSlotD hiEnd desc.sSh = r.sh →
      (∀ s, LebUntouched desc s → lGetSlotD hiEnd s = lGetSlotD hi s) →
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.exitOff ex) #[]) hiEnd hi' := by
    intro hvp r hhi'Sz hP' hA' hS' hO' hiEnd ex hESz hPE hAE hSE hUE
    have hrow : (liveIn.getD (desc.exitOff ex) #[]).size = fn.numSlots.toNat ∧
        (liveIn.getD (desc.exitOff ex) #[]).getD desc.sByte.toNat false = false ∧
        (liveIn.getD (desc.exitOff ex) #[]).getD desc.sLo.toNat false = false ∧
        (liveIn.getD (desc.exitOff ex) #[]).getD desc.sTmp.toNat false = false := by
      cases ex with
      | done => exact ⟨hvp.doneSz, hvp.doneDeadB, hvp.doneDeadL, hvp.doneDeadT⟩
      | fail => exact ⟨hvp.failSz, hvp.failDeadB, hvp.failDeadL, hvp.failDeadT⟩
    refine ⟨hrow.1, hESz.symm ▸ hns, hESz.symm ▸ hhi, hhi'Sz.symm ▸ hns, hhi'Sz.symm ▸ hhi,
      fun s _ hlv ha hb hza hzb => ?_⟩
    rw [← lGetSlotD_eq ha hza, ← lGetSlotD_eq hb hzb]
    by_cases h1 : s = desc.sPtr; · subst h1; rw [hP', hPE]
    by_cases h2 : s = desc.sAcc; · subst h2; rw [hA', hAE]
    by_cases h3 : s = desc.sSh; · subst h3; rw [hS', hSE]
    have h4 : s ≠ desc.sByte := fun h => by subst h; rw [hrow.2.1] at hlv; cases hlv
    have h5 : s ≠ desc.sLo := fun h => by subst h; rw [hrow.2.2.1] at hlv; cases hlv
    have h6 : s ≠ desc.sTmp := fun h => by subst h; rw [hrow.2.2.2] at hlv; cases hlv
    rw [hO' s h1 h2 h3, hUE s ⟨h1, h2, h3, h4, h5, h6⟩]
  generalize hhdr : desc.headerOff = hdr at hchk hpc
  unfold checkLeb128KernelAt at hchk; dsimp only at hchk
  split at hchk; · cases hchk
  cases hz : matchLeb128ZeroInitAt fn slice liveIn hdr with
  | some dZ =>
    rw [hz] at hchk; injection hchk with hdEq; subst hdEq
    unfold_op at hz
    rcases h0 : slice[hdr]? with _ | i0 <;> rw [h0] at hz; · exact opt_none_ne_some hz
    by_cases hi0 : ∃ s1 imm0, i0 = .movI s1 imm0; rotate_left
    · have hok := opt_eq_some_isSome hz
      exfalso; cases i0 <;> first | exact hi0 ⟨_, _, rfl⟩ | exact bool_false_ne_true hok
    rcases hi0 with ⟨s1, imm0, rfl⟩; unp_g imm0 hz; unfold_op at hz
    rcases h1 : slice[hdr + 1]? with _ | i1 <;> rw [h1] at hz; · exact opt_none_ne_some hz
    by_cases hi1 : ∃ s2 imm1, i1 = .movI s2 imm1; rotate_left
    · have hok := opt_eq_some_isSome hz
      exfalso; cases i1 <;> first | exact hi1 ⟨_, _, rfl⟩ | exact bool_false_ne_true hok
    rcases hi1 with ⟨s2, imm1, rfl⟩; unp_g imm1 hz; unfold_op at hz
    cases hloop : matchLeb128LoopAt fn slice liveIn (hdr + 2) with
    | none => try rw [hloop] at hz; exact opt_none_ne_some hz
    | some d0 =>
      try rw [hloop] at hz; dsimp only at hz
      obtain ⟨hcond, hz⟩ := ite_eq_some_elim hz
      injection hz with hdEq; subst hdEq
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨_, hd0Hdr, hvp0, loopDoneOff, hcases0⟩ := matchLeb128LoopAt_cases hloop
      have hvpZ : LebValProps fn.numSlots.toNat liveIn
          { d0 with zeroInit := true, headerOff := hdr } := by
        cases d0; cases hvp0; constructor <;> assumption
      obtain ⟨hmem, hhi'Sz, r0, r, hscan0, hrEq, hexEq, hP', hA', hS', hO'⟩ :=
        execLeb128KernelHi_unpack hvpZ hrun
      dsimp only at hscan0 hrEq hexEq hP' hA' hS' hO'
      simp only [↓reduceIte] at hscan0
      have hhdr2Lt : hdr + 2 < slice.size := by
        rcases hcases0 with ⟨_, hus⟩ | ⟨_, hrs⟩
        · have := hus.hdrEndLt; omega
        · have := hrs.loopDoneLt; have := hrs.loopDoneEq; omega
      obtain ⟨pc0, hi0, hpc0, hsPro, hsz0, hA0, hS0, hO0⟩ :=
        exec_leb128ZeroPrologue hwf hbound hslice hns hhi hmem hvp0 h0 h1 hcond.1 hhdr2Lt hpc
      have hhi0 : hi0.size < USize.size := hsz0 ▸ hhi
      have hns0 : fn.numSlots.toNat * 8 ≤ hi0.size := hsz0.symm ▸ hns
      have hscan0' : scanLeb128U64 mem (lGetSlotD hi0 d0.sPtr) (lGetSlotD hi0 d0.sEnd)
          (lGetSlotD hi0 d0.sAcc) (lGetSlotD hi0 d0.sSh) d0.maxShift d0.ptrCmpGe d0.isRotated =
          some r0 := by
        rw [hO0 d0.sPtr hvp0.ptrAcc hvp0.ptrSh, hO0 d0.sEnd hvp0.endAcc hvp0.endSh, hA0, hS0]
        exact hscan0
      obtain ⟨pcEnd, hiEnd, hpcEnd, hsBody, hszE, hPE, hAE, hSE, hUE⟩ :=
        matchLeb128LoopAt_exec hwf hbound hslice hvp0 hcases0 (hd0Hdr ▸ hpc0) hns0 hhi0 hmem
          hscan0'
      rw [← hrEq] at hpcEnd hPE hAE hSE
      subst exit
      refine ⟨pcEnd, hiEnd, hpcEnd, .trans hsPro hsBody,
        mkAgree hvpZ hhi'Sz hP' hA' hS' hO' hiEnd r.exit (hszE.trans hsz0) hPE hAE hSE
          (fun s hu => (hUE s hu).trans (hO0 s hu.2.1 hu.2.2.1)),
        hszE.trans hsz0, hhi'Sz⟩
  | none =>
    rw [hz] at hchk; dsimp only at hchk
    by_cases hdup : (decide (2 ≤ hdr) &&
        (matchLeb128ZeroInitAt fn slice liveIn (hdr - 2)).isSome) = true
    · simp only [hdup, ↓reduceIte] at hchk; cases hchk
    simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨hziF, _, hvp, loopDoneOff, hcases⟩ := matchLeb128LoopAt_cases hchk
    obtain ⟨hmem, hhi'Sz, r0, r, hscan0, hrEq, hexEq, hP', hA', hS', hO'⟩ :=
      execLeb128KernelHi_unpack hvp hrun
    simp only [hziF, Bool.false_eq_true, ↓reduceIte] at hscan0
    obtain ⟨pcEnd, hiEnd, hpcEnd, hsBody, hszE, hPE, hAE, hSE, hUE⟩ :=
      matchLeb128LoopAt_exec hwf hbound hslice hvp hcases (hhdr ▸ hpc) hns hhi hmem hscan0
    rw [← hrEq] at hpcEnd hPE hAE hSE
    subst exit
    exact ⟨pcEnd, hiEnd, hpcEnd, hsBody,
      mkAgree hvp hhi'Sz hP' hA' hS' hO' hiEnd r.exit hszE hPE hAE hSE hUE, hszE, hhi'Sz⟩

/-- Main Wave-2 soundness theorem for `Leb128Kernel` directly against `BankCfg` /
`PackedStepRel`. -/
public theorem checkLeb128KernelAt_packedStepRel_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : Leb128KernelDesc}
    {c : BankCfg} {hi' : ByteArray} {exit : Leb128Exit} {hhi : c.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLeb128KernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : c.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ c.hi.size) (hbank : CallBankOk c.bank)
    (hrun : execLeb128KernelHi desc c.hi c.mem hhi = some (exit, hi')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff exit ∧
      PackedStepRel P c (.next pcEnd hiEnd c.mem c.bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.exitOff exit) #[]) hiEnd hi' ∧
      hiEnd.size = c.hi.size ∧ hi'.size = c.hi.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz⟩ :=
    checkLeb128KernelAt_localSteps_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toPackedStepRel hbank, hag, hESz, hhi'Sz⟩

/-- Direct multi-step `VM.stepSafe` soundness theorem for `Leb128Kernel`. -/
public theorem checkLeb128KernelAt_vmStepSafe_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : Leb128KernelDesc}
    {s : VM.State} {hi' : ByteArray} {exit : Leb128Exit} {hhi : s.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLeb128KernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : s.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ s.hi.size)
    (hrun : execLeb128KernelHi desc s.hi s.mem hhi = some (exit, hi')) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff exit ∧
      VMSafeSteps P s ⟨pcEnd, hiEnd, s.mem, s.stk, s.retCount⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.exitOff exit) #[]) hiEnd hi' ∧
      hiEnd.size = s.hi.size ∧ hi'.size = s.hi.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz⟩ :=
    checkLeb128KernelAt_localSteps_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toVMSafeSteps s.stk s.retCount, hag, hESz, hhi'Sz⟩

private theorem leb128Desc_eq_of_beq {a b : Leb128KernelDesc} (h : (a == b) = true) : a = b := by
  cases a; cases b
  unfold BEq.beq at h
  dsimp only [instBEqLeb128KernelDesc, instBEqLeb128KernelDesc.beq] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp_all

/-- Side-table validator soundness (matching `checkMemSideTable_sound`). -/
public theorem checkLeb128SideTable_sound {P : Prog} {entries : Array (Nat × Leb128KernelDesc)}
    (hchk : checkLeb128SideTable P entries = true) {i fnIdx : Nat} {desc : Leb128KernelDesc}
    (hget : entries[i]? = some (fnIdx, desc)) :
    ∃ fn, P.fns[fnIdx]? = some fn ∧
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn = true ∧
      checkLeb128KernelAt P.fns fn slice liveIn desc.headerOff = some desc ∧
      leb128DescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true := by
  have hi : i < entries.size :=
    Nat.lt_of_not_ge fun h => by simp [Array.getElem?_eq_none h] at hget
  have h1 := (allBelow_iff entries.size _).mp hchk i hi
  rw [Array.getElem?_eq_getElem hi] at hget
  rw [show entries.getD i (0, default) = (fnIdx, desc) from by
    simpa [Array.getD, hi] using Option.some.inj hget] at h1
  dsimp only at h1
  cases hfn : P.fns[fnIdx]? with
  | none => simp [hfn] at h1
  | some fn =>
    rw [hfn] at h1; simp only [Bool.and_eq_true] at h1
    refine ⟨fn, rfl, h1.1.1, ?_, h1.2⟩
    cases hc : checkLeb128KernelAt P.fns fn (extractSlice P.code fn)
        (computeLiveHints P.fns fn (extractSlice P.code fn)) desc.headerOff with
    | none => rw [hc] at h1; cases h1.1.2
    | some _ => rw [hc] at h1; exact congrArg some (leb128Desc_eq_of_beq h1.1.2)

/-- Slot-bounds and pairwise-distinctness predicate for `Leb128KernelDesc`. -/
public def Leb128DescSlotsOk (ns : Nat) (d : Leb128KernelDesc) : Prop :=
  d.sPtr.toNat < ns ∧ d.sEnd.toNat < ns ∧ d.sAcc.toNat < ns ∧ d.sSh.toNat < ns ∧
  d.sPtr ≠ d.sAcc ∧ d.sPtr ≠ d.sSh ∧ d.sAcc ≠ d.sSh

private theorem lFrameGet_frameSet {ns : Nat} {xs : List UInt64} {d t : Slot} {v : UInt64}
    (hlen : xs.length = ns) (hd : d.toNat < ns) :
    AVM.frameGet (AVM.frameSet xs d v) t = if t = d then v else AVM.frameGet xs t := by
  unfold AVM.frameGet AVM.frameSet
  by_cases he : t = d
  · subst he; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self (hlen ▸ hd)]
  · simp [he, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (Ne.symm fun h => he (UInt16.toNat.inj h))]

/-- Flat-`ByteArray` `execLeb128KernelHi` refines `execLeb128KernelFrame` under dirty
`FrameLiveRel` (matching `execMemKernelHi_refines_frame`). -/
public theorem execLeb128KernelHi_refines_frame {ns : UInt16} {hdrRow exitRow : Array Bool}
    {desc : Leb128KernelDesc} {af : List UInt64} {hi mem hi' : ByteArray} {exit : Leb128Exit}
    (hhi : hi.size < USize.size) (hrel : FrameLiveRel ns hdrRow af hi)
    (hok : Leb128DescSlotsOk ns.toNat desc) (hlive : leb128DescSlotsLive hdrRow desc = true)
    (hexitSz : exitRow.size = ns.toNat)
    (hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sPtr.toNat → u ≠ desc.sAcc.toNat → u ≠ desc.sSh.toNat →
      hdrRow.getD u false = true)
    (hrun : execLeb128KernelHi desc hi mem hhi = some (exit, hi')) :
    ∃ f', execLeb128KernelFrame desc af mem = some (exit, f') ∧
      hi'.size = hi.size ∧ FrameLiveRel ns exitRow f' hi' := by
  obtain ⟨hPtr, hEnd, hAcc, hSh, hPA, hPS, hAS⟩ := hok
  simp only [leb128DescSlotsLive, Bool.and_eq_true, Bool.or_eq_true] at hlive
  obtain ⟨⟨hlP, hlE⟩, hlAZ⟩ := hlive
  have hslotEq : ∀ (s : Slot), s.toNat < ns.toNat → hdrRow.getD s.toNat false = true →
      lGetSlotD hi s = AVM.frameGet af s := fun s hs hlv => by
    have hokS := hrel.slotOk hs; rw [lGetSlotD_eq hokS hhi]; exact hrel.get hs hlv hokS hhi
  rw [execLeb128KernelHi_eq_spec] at hrun
  split at hrun; rotate_left; cases hrun
  rename_i hmem
  split at hrun; rotate_left; cases hrun
  rename_i hOkP
  split at hrun; rotate_left; cases hrun
  rename_i hOkE
  split at hrun; rotate_left; cases hrun
  rename_i hOkA
  split at hrun; rotate_left; cases hrun
  rename_i hOkS
  dsimp only at hrun
  have hEqP : Frame.get hi desc.sPtr hOkP hhi = AVM.frameGet af desc.sPtr :=
    (lGetSlotD_eq hOkP hhi).symm.trans (hslotEq desc.sPtr hPtr hlP)
  have hEqE : Frame.get hi desc.sEnd hOkE hhi = AVM.frameGet af desc.sEnd :=
    (lGetSlotD_eq hOkE hhi).symm.trans (hslotEq desc.sEnd hEnd hlE)
  have hEqA : (if desc.zeroInit then 0 else Frame.get hi desc.sAcc hOkA hhi) =
      (if desc.zeroInit then 0 else AVM.frameGet af desc.sAcc) := by
    cases hzi : desc.zeroInit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hlAZ with h | ⟨hlA, _⟩
      · cases hzi.symm.trans h
      · exact (lGetSlotD_eq hOkA hhi).symm.trans (hslotEq desc.sAcc hAcc hlA)
    · rfl
  have hEqS : (if desc.zeroInit then 0 else Frame.get hi desc.sSh hOkS hhi) =
      (if desc.zeroInit then 0 else AVM.frameGet af desc.sSh) := by
    cases hzi : desc.zeroInit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hlAZ with h | ⟨_, hlS⟩
      · cases hzi.symm.trans h
      · exact (lGetSlotD_eq hOkS hhi).symm.trans (hslotEq desc.sSh hSh hlS)
    · rfl
  cases hres : (if desc.signExt then
      scanLeb128I64 mem (Frame.get hi desc.sPtr hOkP hhi) (Frame.get hi desc.sEnd hOkE hhi)
        (if desc.zeroInit then 0 else Frame.get hi desc.sAcc hOkA hhi)
        (if desc.zeroInit then 0 else Frame.get hi desc.sSh hOkS hhi)
        desc.maxShift desc.ptrCmpGe desc.isRotated
    else
      scanLeb128U64 mem (Frame.get hi desc.sPtr hOkP hhi) (Frame.get hi desc.sEnd hOkE hhi)
        (if desc.zeroInit then 0 else Frame.get hi desc.sAcc hOkA hhi)
        (if desc.zeroInit then 0 else Frame.get hi desc.sSh hOkS hhi)
        desc.maxShift desc.ptrCmpGe desc.isRotated) with
  | none => rw [hres] at hrun; cases hrun
  | some r =>
    rw [hres] at hrun; injection hrun with hp; injection hp with hex hhi'Eq
    have hsz3 : hi'.size = hi.size := by
      rw [← hhi'Eq, lFrameSet_size, lFrameSet_size, lFrameSet_size]
    subst hex; subst hhi'Eq
    let f1 := AVM.frameSet af desc.sPtr r.ptr
    let f2 := AVM.frameSet f1 desc.sAcc r.acc
    let f3 := AVM.frameSet f2 desc.sSh r.sh
    have hlen1 : f1.length = ns.toNat := by simp [f1, AVM.frameSet, hrel.1]
    have hlen2 : f2.length = ns.toNat := by simp [f2, AVM.frameSet, hlen1]
    have hlen3 : f3.length = ns.toNat := by simp [f3, AVM.frameSet, hlen2]
    refine ⟨f3, ?_, hsz3, hlen3, hexitSz, hsz3.symm ▸ hrel.2.2.1, hsz3.symm ▸ hhi,
      fun s hs hlv hokS hszS => ?_⟩
    · unfold execLeb128KernelFrame; simp only [hmem, ↓reduceIte]
      rw [← hEqP, ← hEqE, ← hEqA, ← hEqS, hres]
    · rw [← lGetSlotD_eq hokS hszS]
      rw [lGetSlotD_set_raw, lGetSlotD_set_raw, lGetSlotD_set_raw]
      rw [lFrameGet_frameSet hlen2 hSh, lFrameGet_frameSet hlen1 hAcc,
        lFrameGet_frameSet hrel.1 hPtr]
      by_cases h3 : s = desc.sSh; · simp [h3]
      by_cases h2 : s = desc.sAcc; · simp [h2]
      by_cases h1 : s = desc.sPtr; · simp [h1]
      simp only [h3, h2, h1, ↓reduceIte]
      exact hslotEq s hs (hprop s.toNat hs hlv
        (fun h => h1 (UInt16.toNat.inj h))
        (fun h => h2 (UInt16.toNat.inj h))
        (fun h => h3 (UInt16.toNat.inj h)))

end LeanQbe.T.FastInterp
