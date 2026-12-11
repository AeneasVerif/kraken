import P384AArch64.Mem
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.AArch64
open Kraken.AArch64.Stack

namespace P384.FragTactics

private theorem prog_split_of_slice {p sub : Program} {k : Nat}
    (hdrop : (p.drop k).take sub.length = sub) :
    p = (p.take k ++ sub) ++ p.drop (k + sub.length) := by
  have h1 : sub ++ p.drop (k + sub.length) = p.drop k := by
    rw [← List.drop_drop]
    exact congrArg (· ++ _) hdrop.symm |>.trans (List.take_append_drop sub.length (p.drop k))
  rw [List.append_assoc, h1, List.take_append_drop]

private theorem addrOf_take_len_add {p : Program} [WellFormedLayout p] {k i : Nat}
    (h : k ≤ p.length ∨ i = 0) :
    p.toExecutable.addrOf ((p.take k).length + i) = p.toExecutable.addrOf (k + i) := by
  by_cases hk : k ≤ p.length
  · rw [List.length_take_of_le hk]
  · have hi : i = 0 := h.resolve_left hk
    subst hi
    rw [List.take_of_length_le (by omega), Nat.add_zero, Nat.add_zero]
    simp only [Kraken.Executable.addrOf, Kraken.Executable.sizeBefore]
    have hlen : p.toExecutable.program.length = p.length := by simp [Kraken.Layout.apply]
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem embed_slice (pre sub post : Program)
    [layout : WellFormedLayout ((pre ++ sub) ++ post)] {L : Labels}
    (Q : MachineState → Prop) (init : MachineState)
    (h : letI := (layout.take (pre ++ sub)).drop pre
         Eventually (step1 sub.toExecutable L) Q init) :
    Eventually (step1 ((pre ++ sub) ++ post).toExecutable L) Q init :=
  letI := layout.take (pre ++ sub)
  Eventually.append_left (pre ++ sub) post Q init
    (Eventually.append_right pre sub Q init h)

private theorem embed_split_start {L : Labels} {p₁ sub p₃ : Program}
    [layout : WellFormedLayout ((p₁ ++ sub) ++ p₃)]
    {s : MachineData} {Q : MachineState → Prop}
    (h : letI l₂ := (layout.take (p₁ ++ sub)).drop p₁
         Eventually (step1 sub.toExecutable L) Q ⟨s, l₂.start⟩) :
    Eventually (step1 ((p₁ ++ sub) ++ p₃).toExecutable L) Q
      ⟨s, ((p₁ ++ sub) ++ p₃).toExecutable.addrOf p₁.length⟩ := by
  let l₁₂ : WellFormedLayout (p₁ ++ sub) := layout.take (p₁ ++ sub)
  let l₂ : WellFormedLayout sub := l₁₂.drop p₁
  have hstart : l₂.start = ((p₁ ++ sub) ++ p₃).toExecutable.addrOf p₁.length := by
    have h1 := Kraken.Program.addrOf_drop p₁ sub 0 (l := l₁₂.toLayout)
    have h2 := Kraken.Program.addrOf_take (p₁ ++ sub) p₃ p₁.length (by simp) (l := layout.toLayout)
    rw [Kraken.Executable.addrOf_zero, Nat.add_zero] at h1
    exact h1.trans h2
  exact embed_slice p₁ sub p₃ Q _ (hstart ▸ h)

private theorem step_fragment_split {L : Labels} {p₁ sub p₃ : Program}
    [layout : WellFormedLayout ((p₁ ++ sub) ++ p₃)]
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hs : ∀ [WellFormedLayout sub], FragmentSpec sub Pre Post L)
    (hp : Pre s)
    (hcont : ∀ s₁, Post s s₁ →
      Eventually (step1 ((p₁ ++ sub) ++ p₃).toExecutable L) post
        ⟨s₁, ((p₁ ++ sub) ++ p₃).toExecutable.addrOf (p₁.length + sub.length)⟩) :
    Eventually (step1 ((p₁ ++ sub) ++ p₃).toExecutable L) post
      ⟨s, ((p₁ ++ sub) ++ p₃).toExecutable.addrOf p₁.length⟩ := by
  let l₁₂ : WellFormedLayout (p₁ ++ sub) := layout.take (p₁ ++ sub)
  let l₂ : WellFormedLayout sub := l₁₂.drop p₁
  have hend : sub.toExecutable.addrOf sub.length =
      ((p₁ ++ sub) ++ p₃).toExecutable.addrOf (p₁.length + sub.length) :=
    (Kraken.Program.addrOf_drop p₁ sub sub.length (l := l₁₂.toLayout)).trans
      (Kraken.Program.addrOf_take (p₁ ++ sub) p₃ (p₁.length + sub.length)
        (by simp) (l := layout.toLayout))
  refine eventually_trans _ _ _ _ (embed_split_start (@hs l₂ s hp)) ?_
  rintro ⟨s₁, pc₁⟩ ⟨hpc₁, hp₁⟩
  dsimp only at hpc₁ hp₁
  rw [hpc₁, hend]
  exact hcont s₁ hp₁

theorem step_fragment_slice {L : Labels} {p sub : Program} [layout : WellFormedLayout p]
    {k k' : Nat}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hs : ∀ [WellFormedLayout sub], FragmentSpec sub Pre Post L)
    (hp : Pre s)
    (hcont : ∀ s₁, Post s s₁ →
      Eventually (step1 p.toExecutable L) post ⟨s₁, p.toExecutable.addrOf k'⟩)
    (hk' : k + sub.length = k' := by rfl)
    (hdrop : (p.drop k).take sub.length = sub := by rfl) :
    Eventually (step1 p.toExecutable L) post ⟨s, p.toExecutable.addrOf k⟩ := by
  subst hk'
  have h0 : p.toExecutable.addrOf ((p.take k).length) = p.toExecutable.addrOf k :=
    addrOf_take_len_add (i := 0) (Or.inr rfl)
  have hlen : p.toExecutable.addrOf ((p.take k).length + sub.length) =
      p.toExecutable.addrOf (k + sub.length) := by
    refine addrOf_take_len_add ?_
    by_cases hk : k ≤ p.length
    · exact Or.inl hk
    · right
      have : p.drop k = [] := List.drop_eq_nil_of_le (by omega)
      rw [this, List.take_nil] at hdrop
      simp [← hdrop]
  rw [← h0]
  have hcont' : ∀ s₁, Post s s₁ →
      Eventually (step1 p.toExecutable L) post
        ⟨s₁, p.toExecutable.addrOf ((p.take k).length + sub.length)⟩ := by
    rw [hlen]; exact hcont
  have hsplit := prog_split_of_slice hdrop
  generalize hp₁ : p.take k = p₁ at hsplit hcont' ⊢
  generalize hp₃ : p.drop (k + sub.length) = p₃ at hsplit
  clear hdrop hp₁ hp₃ h0 hlen
  subst hsplit
  exact step_fragment_split hs hp hcont'

private theorem step_call_split {L : Labels} {p₁ sub p₃ : Program}
    [layout : WellFormedLayout ((p₁ ++ sub) ++ p₃)] {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hs : ∀ [WellFormedLayout sub], CallSpec sub ra Pre Post (L := L))
    (hp : Pre s)
    (hcont : ∀ s₁, Post s s₁ → post ⟨s₁, ra⟩) :
    Eventually (step1 ((p₁ ++ sub) ++ p₃).toExecutable L) post
      ⟨s, ((p₁ ++ sub) ++ p₃).toExecutable.addrOf p₁.length⟩ := by
  let l₂ : WellFormedLayout sub := (layout.take (p₁ ++ sub)).drop p₁
  refine eventually_weaken _ _ _ _ ?_ (embed_split_start (@hs l₂ s hp))
  rintro ⟨s₁, pc₁⟩ ⟨hpc₁, hp₁⟩
  dsimp only at hpc₁ hp₁
  rw [hpc₁]
  exact hcont s₁ hp₁

theorem step_call_slice {L : Labels} {p sub : Program} [layout : WellFormedLayout p]
    {k : Nat} {ra : Int64}
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hs : ∀ [WellFormedLayout sub], CallSpec sub ra Pre Post (L := L))
    (hp : Pre s)
    (hcont : ∀ s₁, Post s s₁ → post ⟨s₁, ra⟩)
    (hdrop : (p.drop k).take sub.length = sub := by rfl) :
    Eventually (step1 p.toExecutable L) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have h0 : p.toExecutable.addrOf ((p.take k).length) = p.toExecutable.addrOf k :=
    addrOf_take_len_add (i := 0) (Or.inr rfl)
  rw [← h0]
  have hsplit := prog_split_of_slice hdrop
  generalize hp₁ : p.take k = p₁ at hsplit ⊢
  generalize hp₃ : p.drop (k + sub.length) = p₃ at hsplit
  clear hdrop hp₁ hp₃ h0
  subst hsplit
  exact step_call_split hs hp hcont

theorem step_append_frag {L : Labels} {sub rest : Program}
    [layout : WellFormedLayout (sub ++ rest)]
    {Pre : MachineData → Prop} {Post : MachineData → MachineData → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hs : ∀ [WellFormedLayout sub], FragmentSpec sub Pre Post L)
    (hp : Pre s)
    (hcont : ∀ [l₂ : WellFormedLayout rest], l₂ = layout.drop sub →
      ∀ s₁, Post s s₁ →
        Eventually (step1 rest.toExecutable L) post ⟨s₁, rest.toExecutable.addrOf 0⟩) :
    Eventually (step1 (sub ++ rest).toExecutable L) post ⟨s, (sub ++ rest).toExecutable.addrOf 0⟩ := by
  let l₁ : WellFormedLayout sub := layout.take sub
  let l₂ : WellFormedLayout rest := layout.drop sub
  have hstart : (sub ++ rest).toExecutable.addrOf 0 = l₁.start :=
    (Kraken.Program.addrOf_take sub rest 0 (Nat.zero_le _) (l := layout.toLayout)).symm.trans
      (Kraken.Executable.addrOf_zero (e := sub.toExecutable))
  have hend : sub.toExecutable.addrOf sub.length = rest.toExecutable.addrOf 0 := by
    have h1 := Kraken.Program.addrOf_take sub rest sub.length (Nat.le_refl _) (l := layout.toLayout)
    have h2 := Kraken.Program.addrOf_drop sub rest 0 (l := layout.toLayout)
    rw [Nat.add_zero] at h2
    exact h1.trans h2.symm
  rw [hstart]
  refine eventually_trans _ _ _ _ (Eventually.append_left sub rest _ _ (@hs l₁ s hp)) ?_
  rintro ⟨s₁, pc₁⟩ ⟨hpc₁, hp₁⟩
  dsimp only at hpc₁ hp₁
  rw [hpc₁, hend]
  exact Eventually.append_right sub rest post _ (@hcont l₂ rfl s₁ hp₁)

private partial def evalListLen (l : Lean.Expr) (acc : Nat := 0) : Lean.MetaM (Option Nat) := do
  let l ← Lean.Meta.whnf l
  match_expr l with
  | List.nil _ => return some acc
  | List.cons _ _ tl => evalListLen tl (acc + 1)
  | List.append _ a b =>
    let some na ← evalListLen a 0 | return none
    evalListLen b (acc + na)
  | _ => return none

private partial def evalNatExpr (e : Lean.Expr) : Lean.MetaM (Option Nat) := do
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b =>
    let some na ← evalNatExpr a | return none
    let some nb ← evalNatExpr b | return none
    return some (na + nb)
  | _ =>
  let e ← Lean.Meta.whnf e
  if let some n := e.rawNatLit? then return some n
  match_expr e with
  | Nat.zero => return some 0
  | Nat.succ a => return (← evalNatExpr a).map (· + 1)
  | Nat.add a b =>
    let some na ← evalNatExpr a | return none
    let some nb ← evalNatExpr b | return none
    return some (na + nb)
  | List.length _ xs => evalListLen xs
  | _ => return none

private def extractGoalPcIdx (goalTy : Lean.Expr) : Lean.MetaM Nat := do
  let goalTy ← Lean.Meta.whnfR (← Lean.instantiateMVars goalTy)
  let args := goalTy.getAppArgs
  unless goalTy.isAppOf ``Eventually && args.size ≥ 4 do
    Lean.throwError m!"kfrag/kret: expected Eventually goal, got {goalTy}"
  let init ← Lean.Meta.whnf (args[args.size - 1]!)
  let some pcExpr := init.find? (fun e => e.isAppOfArity ``Kraken.Executable.addrOf 4)
    | Lean.throwError m!"kfrag/kret: could not find Executable.addrOf in init state {init}"
  let some kVal ← evalNatExpr (pcExpr.getArg! 3)
    | Lean.throwError m!"kfrag/kret: could not reduce index {pcExpr.getArg! 3} to a Nat literal"
  return kVal

private def normalizeGoalPcIdx (mvarId : Lean.MVarId) : Lean.MetaM Lean.MVarId := do
  mvarId.withContext do
    let ty ← Lean.instantiateMVars (← mvarId.getType)
    let ty' ← Lean.Meta.transform ty (pre := fun e => do
      if e.isAppOfArity ``Kraken.Executable.addrOf 4 then
        if let some kVal ← evalNatExpr (e.getArg! 3) then
          return .done (e.withApp fun fn args => Lean.mkAppN fn (args.set! 3 (Lean.mkNatLit kVal)))
      return .continue)
    mvarId.change ty'

scoped elab "kfrag " hs:term:max hp:term:max : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let kVal ← extractGoalPcIdx (← goal.getType)
  let kStx := Lean.Syntax.mkNumLit (toString kVal)
  Lean.Elab.Tactic.evalTactic (← `(tactic|
    refine step_fragment_slice (k := $kStx) $hs $hp ?_))
  let goal' ← Lean.Elab.Tactic.getMainGoal
  Lean.Elab.Tactic.replaceMainGoal [← normalizeGoalPcIdx goal']

scoped elab "kret " hs:term:max hp:term:max : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let kVal ← extractGoalPcIdx (← goal.getType)
  let kStx := Lean.Syntax.mkNumLit (toString kVal)
  Lean.Elab.Tactic.evalTactic (← `(tactic|
    refine step_call_slice (k := $kStx) $hs $hp ?_))

scoped macro "step_next" : tactic =>
  `(tactic| (rw [Nat.add_assoc]; dsimp only [Nat.reduceAdd]))

theorem getVReg_V0  (vr : VRegs) : vr.get .V0  = vr.V0  := rfl
theorem getVReg_V1  (vr : VRegs) : vr.get .V1  = vr.V1  := rfl
theorem getVReg_V2  (vr : VRegs) : vr.get .V2  = vr.V2  := rfl
theorem getVReg_V3  (vr : VRegs) : vr.get .V3  = vr.V3  := rfl
theorem getVReg_V4  (vr : VRegs) : vr.get .V4  = vr.V4  := rfl
theorem getVReg_V5  (vr : VRegs) : vr.get .V5  = vr.V5  := rfl
theorem getVReg_V6  (vr : VRegs) : vr.get .V6  = vr.V6  := rfl
theorem getVReg_V7  (vr : VRegs) : vr.get .V7  = vr.V7  := rfl
theorem getVReg_V8  (vr : VRegs) : vr.get .V8  = vr.V8  := rfl
theorem getVReg_V9  (vr : VRegs) : vr.get .V9  = vr.V9  := rfl
theorem getVReg_V10 (vr : VRegs) : vr.get .V10 = vr.V10 := rfl
theorem getVReg_V11 (vr : VRegs) : vr.get .V11 = vr.V11 := rfl
theorem getVReg_V12 (vr : VRegs) : vr.get .V12 = vr.V12 := rfl
theorem getVReg_V13 (vr : VRegs) : vr.get .V13 = vr.V13 := rfl
theorem getVReg_V14 (vr : VRegs) : vr.get .V14 = vr.V14 := rfl
theorem getVReg_V15 (vr : VRegs) : vr.get .V15 = vr.V15 := rfl
theorem getVReg_V16 (vr : VRegs) : vr.get .V16 = vr.V16 := rfl
theorem getVReg_V17 (vr : VRegs) : vr.get .V17 = vr.V17 := rfl
theorem getVReg_V18 (vr : VRegs) : vr.get .V18 = vr.V18 := rfl
theorem getVReg_V19 (vr : VRegs) : vr.get .V19 = vr.V19 := rfl
theorem getVReg_V20 (vr : VRegs) : vr.get .V20 = vr.V20 := rfl
theorem getVReg_V21 (vr : VRegs) : vr.get .V21 = vr.V21 := rfl
theorem getVReg_V22 (vr : VRegs) : vr.get .V22 = vr.V22 := rfl
theorem getVReg_V23 (vr : VRegs) : vr.get .V23 = vr.V23 := rfl
theorem getVReg_V24 (vr : VRegs) : vr.get .V24 = vr.V24 := rfl
theorem getVReg_V25 (vr : VRegs) : vr.get .V25 = vr.V25 := rfl
theorem getVReg_V26 (vr : VRegs) : vr.get .V26 = vr.V26 := rfl
theorem getVReg_V27 (vr : VRegs) : vr.get .V27 = vr.V27 := rfl
theorem getVReg_V28 (vr : VRegs) : vr.get .V28 = vr.V28 := rfl
theorem getVReg_V29 (vr : VRegs) : vr.get .V29 = vr.V29 := rfl
theorem getVReg_V30 (vr : VRegs) : vr.get .V30 = vr.V30 := rfl
theorem getVReg_V31 (vr : VRegs) : vr.get .V31 = vr.V31 := rfl

theorem setVReg_V0_self  (vr : VRegs) (v : BitVec 128) : (vr.set .V0  v).V0  = v := rfl
theorem setVReg_V1_self  (vr : VRegs) (v : BitVec 128) : (vr.set .V1  v).V1  = v := rfl
theorem setVReg_V2_self  (vr : VRegs) (v : BitVec 128) : (vr.set .V2  v).V2  = v := rfl
theorem setVReg_V3_self  (vr : VRegs) (v : BitVec 128) : (vr.set .V3  v).V3  = v := rfl
theorem setVReg_V4_self  (vr : VRegs) (v : BitVec 128) : (vr.set .V4  v).V4  = v := rfl
theorem setVReg_V5_self  (vr : VRegs) (v : BitVec 128) : (vr.set .V5  v).V5  = v := rfl
theorem setVReg_V6_self  (vr : VRegs) (v : BitVec 128) : (vr.set .V6  v).V6  = v := rfl
theorem setVReg_V7_self  (vr : VRegs) (v : BitVec 128) : (vr.set .V7  v).V7  = v := rfl
theorem setVReg_V8_self  (vr : VRegs) (v : BitVec 128) : (vr.set .V8  v).V8  = v := rfl
theorem setVReg_V9_self  (vr : VRegs) (v : BitVec 128) : (vr.set .V9  v).V9  = v := rfl
theorem setVReg_V10_self (vr : VRegs) (v : BitVec 128) : (vr.set .V10 v).V10 = v := rfl
theorem setVReg_V11_self (vr : VRegs) (v : BitVec 128) : (vr.set .V11 v).V11 = v := rfl
theorem setVReg_V12_self (vr : VRegs) (v : BitVec 128) : (vr.set .V12 v).V12 = v := rfl
theorem setVReg_V13_self (vr : VRegs) (v : BitVec 128) : (vr.set .V13 v).V13 = v := rfl
theorem setVReg_V14_self (vr : VRegs) (v : BitVec 128) : (vr.set .V14 v).V14 = v := rfl
theorem setVReg_V15_self (vr : VRegs) (v : BitVec 128) : (vr.set .V15 v).V15 = v := rfl
theorem setVReg_V16_self (vr : VRegs) (v : BitVec 128) : (vr.set .V16 v).V16 = v := rfl
theorem setVReg_V17_self (vr : VRegs) (v : BitVec 128) : (vr.set .V17 v).V17 = v := rfl
theorem setVReg_V18_self (vr : VRegs) (v : BitVec 128) : (vr.set .V18 v).V18 = v := rfl
theorem setVReg_V19_self (vr : VRegs) (v : BitVec 128) : (vr.set .V19 v).V19 = v := rfl
theorem setVReg_V20_self (vr : VRegs) (v : BitVec 128) : (vr.set .V20 v).V20 = v := rfl
theorem setVReg_V21_self (vr : VRegs) (v : BitVec 128) : (vr.set .V21 v).V21 = v := rfl
theorem setVReg_V22_self (vr : VRegs) (v : BitVec 128) : (vr.set .V22 v).V22 = v := rfl
theorem setVReg_V23_self (vr : VRegs) (v : BitVec 128) : (vr.set .V23 v).V23 = v := rfl
theorem setVReg_V24_self (vr : VRegs) (v : BitVec 128) : (vr.set .V24 v).V24 = v := rfl
theorem setVReg_V25_self (vr : VRegs) (v : BitVec 128) : (vr.set .V25 v).V25 = v := rfl
theorem setVReg_V26_self (vr : VRegs) (v : BitVec 128) : (vr.set .V26 v).V26 = v := rfl
theorem setVReg_V27_self (vr : VRegs) (v : BitVec 128) : (vr.set .V27 v).V27 = v := rfl
theorem setVReg_V28_self (vr : VRegs) (v : BitVec 128) : (vr.set .V28 v).V28 = v := rfl
theorem setVReg_V29_self (vr : VRegs) (v : BitVec 128) : (vr.set .V29 v).V29 = v := rfl
theorem setVReg_V30_self (vr : VRegs) (v : BitVec 128) : (vr.set .V30 v).V30 = v := rfl
theorem setVReg_V31_self (vr : VRegs) (v : BitVec 128) : (vr.set .V31 v).V31 = v := rfl

theorem setVReg_V0_ne  (vr : VRegs) {r : VReg} (h : r ≠ .V0)  (v : BitVec 128) : (vr.set r v).V0  = vr.V0  := getVReg_setVReg_ne vr h v
theorem setVReg_V1_ne  (vr : VRegs) {r : VReg} (h : r ≠ .V1)  (v : BitVec 128) : (vr.set r v).V1  = vr.V1  := getVReg_setVReg_ne vr h v
theorem setVReg_V2_ne  (vr : VRegs) {r : VReg} (h : r ≠ .V2)  (v : BitVec 128) : (vr.set r v).V2  = vr.V2  := getVReg_setVReg_ne vr h v
theorem setVReg_V3_ne  (vr : VRegs) {r : VReg} (h : r ≠ .V3)  (v : BitVec 128) : (vr.set r v).V3  = vr.V3  := getVReg_setVReg_ne vr h v
theorem setVReg_V4_ne  (vr : VRegs) {r : VReg} (h : r ≠ .V4)  (v : BitVec 128) : (vr.set r v).V4  = vr.V4  := getVReg_setVReg_ne vr h v
theorem setVReg_V5_ne  (vr : VRegs) {r : VReg} (h : r ≠ .V5)  (v : BitVec 128) : (vr.set r v).V5  = vr.V5  := getVReg_setVReg_ne vr h v
theorem setVReg_V6_ne  (vr : VRegs) {r : VReg} (h : r ≠ .V6)  (v : BitVec 128) : (vr.set r v).V6  = vr.V6  := getVReg_setVReg_ne vr h v
theorem setVReg_V7_ne  (vr : VRegs) {r : VReg} (h : r ≠ .V7)  (v : BitVec 128) : (vr.set r v).V7  = vr.V7  := getVReg_setVReg_ne vr h v
theorem setVReg_V8_ne  (vr : VRegs) {r : VReg} (h : r ≠ .V8)  (v : BitVec 128) : (vr.set r v).V8  = vr.V8  := getVReg_setVReg_ne vr h v
theorem setVReg_V9_ne  (vr : VRegs) {r : VReg} (h : r ≠ .V9)  (v : BitVec 128) : (vr.set r v).V9  = vr.V9  := getVReg_setVReg_ne vr h v
theorem setVReg_V10_ne (vr : VRegs) {r : VReg} (h : r ≠ .V10) (v : BitVec 128) : (vr.set r v).V10 = vr.V10 := getVReg_setVReg_ne vr h v
theorem setVReg_V11_ne (vr : VRegs) {r : VReg} (h : r ≠ .V11) (v : BitVec 128) : (vr.set r v).V11 = vr.V11 := getVReg_setVReg_ne vr h v
theorem setVReg_V12_ne (vr : VRegs) {r : VReg} (h : r ≠ .V12) (v : BitVec 128) : (vr.set r v).V12 = vr.V12 := getVReg_setVReg_ne vr h v
theorem setVReg_V13_ne (vr : VRegs) {r : VReg} (h : r ≠ .V13) (v : BitVec 128) : (vr.set r v).V13 = vr.V13 := getVReg_setVReg_ne vr h v
theorem setVReg_V14_ne (vr : VRegs) {r : VReg} (h : r ≠ .V14) (v : BitVec 128) : (vr.set r v).V14 = vr.V14 := getVReg_setVReg_ne vr h v
theorem setVReg_V15_ne (vr : VRegs) {r : VReg} (h : r ≠ .V15) (v : BitVec 128) : (vr.set r v).V15 = vr.V15 := getVReg_setVReg_ne vr h v
theorem setVReg_V16_ne (vr : VRegs) {r : VReg} (h : r ≠ .V16) (v : BitVec 128) : (vr.set r v).V16 = vr.V16 := getVReg_setVReg_ne vr h v
theorem setVReg_V17_ne (vr : VRegs) {r : VReg} (h : r ≠ .V17) (v : BitVec 128) : (vr.set r v).V17 = vr.V17 := getVReg_setVReg_ne vr h v
theorem setVReg_V18_ne (vr : VRegs) {r : VReg} (h : r ≠ .V18) (v : BitVec 128) : (vr.set r v).V18 = vr.V18 := getVReg_setVReg_ne vr h v
theorem setVReg_V19_ne (vr : VRegs) {r : VReg} (h : r ≠ .V19) (v : BitVec 128) : (vr.set r v).V19 = vr.V19 := getVReg_setVReg_ne vr h v
theorem setVReg_V20_ne (vr : VRegs) {r : VReg} (h : r ≠ .V20) (v : BitVec 128) : (vr.set r v).V20 = vr.V20 := getVReg_setVReg_ne vr h v
theorem setVReg_V21_ne (vr : VRegs) {r : VReg} (h : r ≠ .V21) (v : BitVec 128) : (vr.set r v).V21 = vr.V21 := getVReg_setVReg_ne vr h v
theorem setVReg_V22_ne (vr : VRegs) {r : VReg} (h : r ≠ .V22) (v : BitVec 128) : (vr.set r v).V22 = vr.V22 := getVReg_setVReg_ne vr h v
theorem setVReg_V23_ne (vr : VRegs) {r : VReg} (h : r ≠ .V23) (v : BitVec 128) : (vr.set r v).V23 = vr.V23 := getVReg_setVReg_ne vr h v
theorem setVReg_V24_ne (vr : VRegs) {r : VReg} (h : r ≠ .V24) (v : BitVec 128) : (vr.set r v).V24 = vr.V24 := getVReg_setVReg_ne vr h v
theorem setVReg_V25_ne (vr : VRegs) {r : VReg} (h : r ≠ .V25) (v : BitVec 128) : (vr.set r v).V25 = vr.V25 := getVReg_setVReg_ne vr h v
theorem setVReg_V26_ne (vr : VRegs) {r : VReg} (h : r ≠ .V26) (v : BitVec 128) : (vr.set r v).V26 = vr.V26 := getVReg_setVReg_ne vr h v
theorem setVReg_V27_ne (vr : VRegs) {r : VReg} (h : r ≠ .V27) (v : BitVec 128) : (vr.set r v).V27 = vr.V27 := getVReg_setVReg_ne vr h v
theorem setVReg_V28_ne (vr : VRegs) {r : VReg} (h : r ≠ .V28) (v : BitVec 128) : (vr.set r v).V28 = vr.V28 := getVReg_setVReg_ne vr h v
theorem setVReg_V29_ne (vr : VRegs) {r : VReg} (h : r ≠ .V29) (v : BitVec 128) : (vr.set r v).V29 = vr.V29 := getVReg_setVReg_ne vr h v
theorem setVReg_V30_ne (vr : VRegs) {r : VReg} (h : r ≠ .V30) (v : BitVec 128) : (vr.set r v).V30 = vr.V30 := getVReg_setVReg_ne vr h v
theorem setVReg_V31_ne (vr : VRegs) {r : VReg} (h : r ≠ .V31) (v : BitVec 128) : (vr.set r v).V31 = vr.V31 := getVReg_setVReg_ne vr h v

syntax "simp_xreg_fast" (ppSpace Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| simp_xreg_fast $[$loc]?) =>
    `(tactic| try simp (disch := first | decide | assumption | (symm; assumption)) only
      [setRegOrSp64_reg, setRegOrZr64_reg, setRegOrZr64_xzr,
       getRegOrSp64_sp, getRegOrSp64_reg, getRegOrZr64_xzr, getRegOrZr64_reg,
       getXReg_setXReg_self, getXReg_setXReg_ne, getRegOrZr64_setXReg_self,
       getRegOrZr64_setXReg_ne, getRegOrSp64_setXReg_self, setXReg_SP,
       getRegOrZr64_setRegOrSp64_sp, setRegOrSp64_sp_SP, getXReg_setRegOrSp64_sp,
       setXReg_X0_self, setXReg_X1_self, setXReg_X2_self, setXReg_X3_self, setXReg_X4_self,
       setXReg_X5_self, setXReg_X6_self, setXReg_X7_self, setXReg_X8_self, setXReg_X9_self,
       setXReg_X10_self, setXReg_X11_self, setXReg_X12_self, setXReg_X13_self, setXReg_X14_self,
       setXReg_X15_self, setXReg_X16_self, setXReg_X17_self, setXReg_X18_self, setXReg_X19_self,
       setXReg_X20_self, setXReg_X21_self, setXReg_X22_self, setXReg_X23_self, setXReg_X24_self,
       setXReg_X25_self, setXReg_X26_self, setXReg_X27_self, setXReg_X28_self, setXReg_X29_self,
       setXReg_X30_self,
       setXReg_X0_ne, setXReg_X1_ne, setXReg_X2_ne, setXReg_X3_ne, setXReg_X4_ne,
       setXReg_X5_ne, setXReg_X6_ne, setXReg_X7_ne, setXReg_X8_ne, setXReg_X9_ne,
       setXReg_X10_ne, setXReg_X11_ne, setXReg_X12_ne, setXReg_X13_ne, setXReg_X14_ne,
       setXReg_X15_ne, setXReg_X16_ne, setXReg_X17_ne, setXReg_X18_ne, setXReg_X19_ne,
       setXReg_X20_ne, setXReg_X21_ne, setXReg_X22_ne, setXReg_X23_ne, setXReg_X24_ne,
       setXReg_X25_ne, setXReg_X26_ne, setXReg_X27_ne, setXReg_X28_ne, setXReg_X29_ne,
       setXReg_X30_ne,
       setRegOrSp64_sp_X0, setRegOrSp64_sp_X1, setRegOrSp64_sp_X2, setRegOrSp64_sp_X3,
       setRegOrSp64_sp_X4, setRegOrSp64_sp_X5, setRegOrSp64_sp_X6, setRegOrSp64_sp_X7,
       setRegOrSp64_sp_X8, setRegOrSp64_sp_X9, setRegOrSp64_sp_X10, setRegOrSp64_sp_X11,
       setRegOrSp64_sp_X12, setRegOrSp64_sp_X13, setRegOrSp64_sp_X14, setRegOrSp64_sp_X15,
       setRegOrSp64_sp_X16, setRegOrSp64_sp_X17, setRegOrSp64_sp_X18, setRegOrSp64_sp_X19,
       setRegOrSp64_sp_X20, setRegOrSp64_sp_X21, setRegOrSp64_sp_X22, setRegOrSp64_sp_X23,
       setRegOrSp64_sp_X24, setRegOrSp64_sp_X25, setRegOrSp64_sp_X26, setRegOrSp64_sp_X27,
       setRegOrSp64_sp_X28, setRegOrSp64_sp_X29, setRegOrSp64_sp_X30,
       UInt64.toBitVec_ofBitVec, UInt64.toBitVec_zero] $[$loc]?)

scoped syntax "simp_xreg" (ppSpace Lean.Parser.Tactic.location)? : tactic
scoped macro_rules
  | `(tactic| simp_xreg $[$loc]?) =>
    `(tactic| try simp (disch := first | decide | assumption | (symm; assumption) | grind) only
      [setRegOrSp64_reg, setRegOrZr64_reg, setRegOrZr64_xzr,
       getRegOrSp64_sp, getRegOrSp64_reg, getRegOrZr64_xzr, getRegOrZr64_reg,
       getXReg_setXReg_self, getXReg_setXReg_ne, getRegOrZr64_setXReg_self,
       getRegOrZr64_setXReg_ne, getRegOrSp64_setXReg_self, setXReg_SP,
       getRegOrZr64_setRegOrSp64_sp, setRegOrSp64_sp_SP, getXReg_setRegOrSp64_sp,
       setXReg_X0_self, setXReg_X1_self, setXReg_X2_self, setXReg_X3_self, setXReg_X4_self,
       setXReg_X5_self, setXReg_X6_self, setXReg_X7_self, setXReg_X8_self, setXReg_X9_self,
       setXReg_X10_self, setXReg_X11_self, setXReg_X12_self, setXReg_X13_self, setXReg_X14_self,
       setXReg_X15_self, setXReg_X16_self, setXReg_X17_self, setXReg_X18_self, setXReg_X19_self,
       setXReg_X20_self, setXReg_X21_self, setXReg_X22_self, setXReg_X23_self, setXReg_X24_self,
       setXReg_X25_self, setXReg_X26_self, setXReg_X27_self, setXReg_X28_self, setXReg_X29_self,
       setXReg_X30_self,
       setXReg_X0_ne, setXReg_X1_ne, setXReg_X2_ne, setXReg_X3_ne, setXReg_X4_ne,
       setXReg_X5_ne, setXReg_X6_ne, setXReg_X7_ne, setXReg_X8_ne, setXReg_X9_ne,
       setXReg_X10_ne, setXReg_X11_ne, setXReg_X12_ne, setXReg_X13_ne, setXReg_X14_ne,
       setXReg_X15_ne, setXReg_X16_ne, setXReg_X17_ne, setXReg_X18_ne, setXReg_X19_ne,
       setXReg_X20_ne, setXReg_X21_ne, setXReg_X22_ne, setXReg_X23_ne, setXReg_X24_ne,
       setXReg_X25_ne, setXReg_X26_ne, setXReg_X27_ne, setXReg_X28_ne, setXReg_X29_ne,
       setXReg_X30_ne,
       setRegOrSp64_sp_X0, setRegOrSp64_sp_X1, setRegOrSp64_sp_X2, setRegOrSp64_sp_X3,
       setRegOrSp64_sp_X4, setRegOrSp64_sp_X5, setRegOrSp64_sp_X6, setRegOrSp64_sp_X7,
       setRegOrSp64_sp_X8, setRegOrSp64_sp_X9, setRegOrSp64_sp_X10, setRegOrSp64_sp_X11,
       setRegOrSp64_sp_X12, setRegOrSp64_sp_X13, setRegOrSp64_sp_X14, setRegOrSp64_sp_X15,
       setRegOrSp64_sp_X16, setRegOrSp64_sp_X17, setRegOrSp64_sp_X18, setRegOrSp64_sp_X19,
       setRegOrSp64_sp_X20, setRegOrSp64_sp_X21, setRegOrSp64_sp_X22, setRegOrSp64_sp_X23,
       setRegOrSp64_sp_X24, setRegOrSp64_sp_X25, setRegOrSp64_sp_X26, setRegOrSp64_sp_X27,
       setRegOrSp64_sp_X28, setRegOrSp64_sp_X29, setRegOrSp64_sp_X30,
       UInt64.toBitVec_ofBitVec, UInt64.toBitVec_zero] $[$loc]?)

syntax "simp_vreg_fast" (ppSpace Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| simp_vreg_fast $[$loc]?) =>
    `(tactic| try simp (disch := first | decide | assumption | (symm; assumption)) only
      [VReg.next, VReg.toNat, VReg.ofNatMod32, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod,
       getVReg_setVReg_self, getVReg_setVReg_ne,
       getVReg_V0, getVReg_V1, getVReg_V2, getVReg_V3, getVReg_V4, getVReg_V5, getVReg_V6, getVReg_V7,
       getVReg_V8, getVReg_V9, getVReg_V10, getVReg_V11, getVReg_V12, getVReg_V13, getVReg_V14, getVReg_V15,
       getVReg_V16, getVReg_V17, getVReg_V18, getVReg_V19, getVReg_V20, getVReg_V21, getVReg_V22, getVReg_V23,
       getVReg_V24, getVReg_V25, getVReg_V26, getVReg_V27, getVReg_V28, getVReg_V29, getVReg_V30, getVReg_V31,
       setVReg_V0_self, setVReg_V1_self, setVReg_V2_self, setVReg_V3_self,
       setVReg_V4_self, setVReg_V5_self, setVReg_V6_self, setVReg_V7_self,
       setVReg_V8_self, setVReg_V9_self, setVReg_V10_self, setVReg_V11_self,
       setVReg_V12_self, setVReg_V13_self, setVReg_V14_self, setVReg_V15_self,
       setVReg_V16_self, setVReg_V17_self, setVReg_V18_self, setVReg_V19_self,
       setVReg_V20_self, setVReg_V21_self, setVReg_V22_self, setVReg_V23_self,
       setVReg_V24_self, setVReg_V25_self, setVReg_V26_self, setVReg_V27_self,
       setVReg_V28_self, setVReg_V29_self, setVReg_V30_self, setVReg_V31_self,
       setVReg_V0_ne, setVReg_V1_ne, setVReg_V2_ne, setVReg_V3_ne,
       setVReg_V4_ne, setVReg_V5_ne, setVReg_V6_ne, setVReg_V7_ne,
       setVReg_V8_ne, setVReg_V9_ne, setVReg_V10_ne, setVReg_V11_ne,
       setVReg_V12_ne, setVReg_V13_ne, setVReg_V14_ne, setVReg_V15_ne,
       setVReg_V16_ne, setVReg_V17_ne, setVReg_V18_ne, setVReg_V19_ne,
       setVReg_V20_ne, setVReg_V21_ne, setVReg_V22_ne, setVReg_V23_ne,
       setVReg_V24_ne, setVReg_V25_ne, setVReg_V26_ne, setVReg_V27_ne,
       setVReg_V28_ne, setVReg_V29_ne, setVReg_V30_ne, setVReg_V31_ne] $[$loc]?)

scoped syntax "simp_vreg" (ppSpace Lean.Parser.Tactic.location)? : tactic
scoped macro_rules
  | `(tactic| simp_vreg $[$loc]?) =>
    `(tactic| simp_vreg_fast $[$loc]?)

scoped macro "sep_lift " hp:term:max hm:term:max : term =>
  `(sep_mp ((Std.ExtHashMap.sep_assoc _ _ _).trans (congrArg _ (Std.ExtHashMap.sep_comm _ _)))
    (Std.ExtHashMap.sep_lift_right $hp (sep_mp (Std.ExtHashMap.sep_comm _ _) $hm)))

end P384.FragTactics
