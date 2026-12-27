/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnTokenNet

/-!
# Stream-Slice Channel Algebra & Per-Stage IO Compression (`Ed25519_3Bio.KahnIoEpoch`)

Zero-Kraken-TCB channel-stream engine built on top of `KahnTokenNet`:
1. `IoStepOk` + `liftIoInv_comm_step`: lifts any compressed-IO channel invariant directly into
   `Kahn3CoreSpecCt.comm_step` (automatically discharging all `.pure` and `.readClk` steps).
2. `ListMatchOpt` + FIFO stream-slice push/pop/done theorems (`listMatchOpt_push_slice`,
   `listMatchOpt_pop_slice`, `listMatchOpt_all_some_eq`) for arbitrary-interleaving FIFO proofs.
3. Closed-form `ioOfTrace_*` reductions for all verified Core 0, Core 1, and Core 2 stages.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Compressed-IO Step Lifting (`IoStepOk` -> `Kahn3CoreSpecCt.comm_step`) -/

/-- Single-step invariant preservation on compressed IO traces `io : Fin 3 → List BioIoOp`. -/
def IoStepOk (io : Fin 3 → List BioIoOp)
    (IoInv : Nat × Nat × Nat → BioSharedState → Prop) : Prop :=
  ∀ q sh c (hq : progGet q c < (io c).length), IoInv q sh →
    let q' := progInc q c
    match (io c)[progGet q c]'hq with
    | .pure | .readClk => IoInv q' sh
    | .fifoPush fid val =>
      (sh.fifos.get fid).writable = true →
      IoInv q' { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPushAny fid =>
      (sh.fifos.get fid).writable = true →
      ∀ val, IoInv q' { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPop fid val =>
      (sh.fifos.get fid).readable = true →
      (∃ rest, (sh.fifos.get fid).entries = val :: rest) ∧
      IoInv q' { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    | .evSet mask => IoInv q' { sh with eventBits := sh.eventBits ||| mask }
    | .evClr mask => IoInv q' { sh with eventBits := sh.eventBits &&& ~~~mask }
    | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32 → IoInv q' sh
    | .halt => c = 0 ∧ IoInv q' sh

/-- Lift `IoStepOk` on compressed `ioOfTrace (tr c)` directly into the full instruction-level
`comm_step` obligation of `Kahn3CoreSpecCt`. -/
theorem liftIoInv_comm_step (tr : Fin 3 → List (BitVec 32 × BioIoOp))
    (IoInv : Nat × Nat × Nat → BioSharedState → Prop)
    (hStep : IoStepOk (fun c => ioOfTrace (tr c)) IoInv)
    (hHaltLast : ∀ k (hk : k < (tr 0).length), ((tr 0)[k]'hk).2 = .halt → k + 1 = (tr 0).length)
    (p : Nat × Nat × Nat) (sh : BioSharedState) (c : Fin 3)
    (hk : progGet p c < (tr c).length) (hI : IoInv (ioProg tr p) sh) :
    let p' := progInc p c
    match ((tr c)[progGet p c]'hk).2 with
    | .pure | .readClk => IoInv (ioProg tr p') sh
    | .fifoPush fid val =>
      (sh.fifos.get fid).writable = true →
      IoInv (ioProg tr p') { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPushAny fid =>
      (sh.fifos.get fid).writable = true →
      ∀ val,
        IoInv (ioProg tr p') { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPop fid val =>
      (sh.fifos.get fid).readable = true →
      (∃ rest, (sh.fifos.get fid).entries = val :: rest) ∧
      IoInv (ioProg tr p') { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    | .evSet mask => IoInv (ioProg tr p') { sh with eventBits := sh.eventBits ||| mask }
    | .evClr mask => IoInv (ioProg tr p') { sh with eventBits := sh.eventBits &&& ~~~mask }
    | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32 → IoInv (ioProg tr p') sh
    | .halt => c = 0 ∧ p.1 + 1 = (tr 0).length ∧ IoInv (ioProg tr p') sh := by
  dsimp only
  cases hop : ((tr c)[progGet p c]'hk).2 with
  | pure =>
    have hf : isCommOp ((tr c)[progGet p c]'hk).2 = false := by rw [hop]; rfl
    rw [ioProg_inc_of_false tr p c hk hf]
    exact hI
  | readClk =>
    have hf : isCommOp ((tr c)[progGet p c]'hk).2 = false := by rw [hop]; rfl
    rw [ioProg_inc_of_false tr p c hk hf]
    exact hI
  | fifoPush fid val =>
    have ht : isCommOp ((tr c)[progGet p c]'hk).2 = true := by rw [hop]; rfl
    rw [ioProg_inc_of_true tr p c hk ht]
    obtain ⟨_, hlt, hEl⟩ := ioPos_step_of_true (tr c) (progGet p c) hk ht
    have hq : progGet (ioProg tr p) c < (ioOfTrace (tr c)).length := by
      rw [progGet_ioProg]
      exact hlt
    have hs := hStep (ioProg tr p) sh c hq hI
    have hEq : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq = .fifoPush fid val := by
      have h1 : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq =
          (ioOfTrace (tr c))[ioPos (tr c) (progGet p c)]'hlt := by
        congr 1
        exact progGet_ioProg tr p c
      rw [h1, hEl, hop]
    dsimp only at hs
    rw [hEq] at hs
    exact hs
  | fifoPushAny fid =>
    have ht : isCommOp ((tr c)[progGet p c]'hk).2 = true := by rw [hop]; rfl
    rw [ioProg_inc_of_true tr p c hk ht]
    obtain ⟨_, hlt, hEl⟩ := ioPos_step_of_true (tr c) (progGet p c) hk ht
    have hq : progGet (ioProg tr p) c < (ioOfTrace (tr c)).length := by
      rw [progGet_ioProg]
      exact hlt
    have hs := hStep (ioProg tr p) sh c hq hI
    have hEq : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq = .fifoPushAny fid := by
      have h1 : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq =
          (ioOfTrace (tr c))[ioPos (tr c) (progGet p c)]'hlt := by
        congr 1
        exact progGet_ioProg tr p c
      rw [h1, hEl, hop]
    dsimp only at hs
    rw [hEq] at hs
    exact hs
  | fifoPop fid val =>
    have ht : isCommOp ((tr c)[progGet p c]'hk).2 = true := by rw [hop]; rfl
    rw [ioProg_inc_of_true tr p c hk ht]
    obtain ⟨_, hlt, hEl⟩ := ioPos_step_of_true (tr c) (progGet p c) hk ht
    have hq : progGet (ioProg tr p) c < (ioOfTrace (tr c)).length := by
      rw [progGet_ioProg]
      exact hlt
    have hs := hStep (ioProg tr p) sh c hq hI
    have hEq : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq = .fifoPop fid val := by
      have h1 : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq =
          (ioOfTrace (tr c))[ioPos (tr c) (progGet p c)]'hlt := by
        congr 1
        exact progGet_ioProg tr p c
      rw [h1, hEl, hop]
    dsimp only at hs
    rw [hEq] at hs
    exact hs
  | evSet mask =>
    have ht : isCommOp ((tr c)[progGet p c]'hk).2 = true := by rw [hop]; rfl
    rw [ioProg_inc_of_true tr p c hk ht]
    obtain ⟨_, hlt, hEl⟩ := ioPos_step_of_true (tr c) (progGet p c) hk ht
    have hq : progGet (ioProg tr p) c < (ioOfTrace (tr c)).length := by
      rw [progGet_ioProg]
      exact hlt
    have hs := hStep (ioProg tr p) sh c hq hI
    have hEq : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq = .evSet mask := by
      have h1 : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq =
          (ioOfTrace (tr c))[ioPos (tr c) (progGet p c)]'hlt := by
        congr 1
        exact progGet_ioProg tr p c
      rw [h1, hEl, hop]
    dsimp only at hs
    rw [hEq] at hs
    exact hs
  | evClr mask =>
    have ht : isCommOp ((tr c)[progGet p c]'hk).2 = true := by rw [hop]; rfl
    rw [ioProg_inc_of_true tr p c hk ht]
    obtain ⟨_, hlt, hEl⟩ := ioPos_step_of_true (tr c) (progGet p c) hk ht
    have hq : progGet (ioProg tr p) c < (ioOfTrace (tr c)).length := by
      rw [progGet_ioProg]
      exact hlt
    have hs := hStep (ioProg tr p) sh c hq hI
    have hEq : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq = .evClr mask := by
      have h1 : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq =
          (ioOfTrace (tr c))[ioPos (tr c) (progGet p c)]'hlt := by
        congr 1
        exact progGet_ioProg tr p c
      rw [h1, hEl, hop]
    dsimp only at hs
    rw [hEq] at hs
    exact hs
  | evWait mask =>
    have ht : isCommOp ((tr c)[progGet p c]'hk).2 = true := by rw [hop]; rfl
    rw [ioProg_inc_of_true tr p c hk ht]
    obtain ⟨_, hlt, hEl⟩ := ioPos_step_of_true (tr c) (progGet p c) hk ht
    have hq : progGet (ioProg tr p) c < (ioOfTrace (tr c)).length := by
      rw [progGet_ioProg]
      exact hlt
    have hs := hStep (ioProg tr p) sh c hq hI
    have hEq : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq = .evWait mask := by
      have h1 : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq =
          (ioOfTrace (tr c))[ioPos (tr c) (progGet p c)]'hlt := by
        congr 1
        exact progGet_ioProg tr p c
      rw [h1, hEl, hop]
    dsimp only at hs
    rw [hEq] at hs
    exact hs
  | halt =>
    have ht : isCommOp ((tr c)[progGet p c]'hk).2 = true := by rw [hop]; rfl
    rw [ioProg_inc_of_true tr p c hk ht]
    obtain ⟨_, hlt, hEl⟩ := ioPos_step_of_true (tr c) (progGet p c) hk ht
    have hq : progGet (ioProg tr p) c < (ioOfTrace (tr c)).length := by
      rw [progGet_ioProg]
      exact hlt
    have hs := hStep (ioProg tr p) sh c hq hI
    have hEq : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq = .halt := by
      have h1 : (ioOfTrace (tr c))[progGet (ioProg tr p) c]'hq =
          (ioOfTrace (tr c))[ioPos (tr c) (progGet p c)]'hlt := by
        congr 1
        exact progGet_ioProg tr p c
      rw [h1, hEl, hop]
    dsimp only at hs
    rw [hEq] at hs
    rcases hs with ⟨hc0, hNext⟩
    subst hc0
    exact ⟨rfl, hHaltLast p.1 hk hop, hNext⟩

/-! ## 2. FIFO Stream-Slice Algebra (`ListMatchOpt`) -/

/-- Pointwise match between a concrete FIFO contents list and a wildcard-capable stream slice. -/
def OptWordMatch (v : BitVec 32) : Option (BitVec 32) → Prop
  | none => True
  | some w => v = w

/-- `xs` matches `os` element-by-element (`none` matches any word, `some w` matches `w`). -/
def ListMatchOpt : List (BitVec 32) → List (Option (BitVec 32)) → Prop
  | [], [] => True
  | v :: vs, o :: os => OptWordMatch v o ∧ ListMatchOpt vs os
  | _, _ => False

theorem listMatchOpt_length {xs : List (BitVec 32)} {os : List (Option (BitVec 32))}
    (h : ListMatchOpt xs os) : xs.length = os.length := by
  induction xs generalizing os with
  | nil =>
    cases os with
    | nil => rfl
    | cons _ _ => exact False.elim h
  | cons v vs ih =>
    cases os with
    | nil => exact False.elim h
    | cons o os =>
      simp only [List.length_cons]
      exact congrArg Nat.succ (ih h.2)

theorem listMatchOpt_append {xs₁ xs₂ : List (BitVec 32)} {os₁ os₂ : List (Option (BitVec 32))}
    (h₁ : ListMatchOpt xs₁ os₁) (h₂ : ListMatchOpt xs₂ os₂) :
    ListMatchOpt (xs₁ ++ xs₂) (os₁ ++ os₂) := by
  induction xs₁ generalizing os₁ with
  | nil =>
    cases os₁ with
    | nil => exact h₂
    | cons _ _ => exact False.elim h₁
  | cons v vs ih =>
    cases os₁ with
    | nil => exact False.elim h₁
    | cons o os => exact ⟨h₁.1, ih h₁.2⟩

theorem listMatchOpt_all_some_eq {xs ys : List (BitVec 32)}
    (h : ListMatchOpt xs (ys.map some)) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => exact False.elim h
  | cons v vs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys =>
      rcases h with ⟨hEq, hRest⟩
      exact congr (congrArg List.cons hEq) (ih hRest)

theorem listMatchOpt_of_eq {xs : List (BitVec 32)} : ListMatchOpt xs (xs.map some) := by
  induction xs with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl, ih⟩

/-- Appending one pushed word `v` advances the stream slice `[a .. b)` to `[a .. b + 1)`. -/
theorem listMatchOpt_push_slice {S : List (Option (BitVec 32))} {xs : List (BitVec 32)}
    {a b : Nat} {v : BitVec 32} {o : Option (BitVec 32)}
    (hM : ListMatchOpt xs ((S.drop a).take (b - a)))
    (hab : a ≤ b) (hb : S[b]? = some o) (hv : OptWordMatch v o) :
    ListMatchOpt (xs ++ [v]) ((S.drop a).take (b + 1 - a)) := by
  have hTake : (S.drop a).take (b + 1 - a) = (S.drop a).take (b - a) ++ [o] := by
    rw [show b + 1 - a = (b - a) + 1 by omega, List.take_add_one, List.getElem?_drop,
      show a + (b - a) = b by omega, hb]
    rfl
  rw [hTake]
  exact listMatchOpt_append hM ⟨hv, trivial⟩

/-- Popping from a non-empty FIFO matching `[a .. b)` yields `S[a]` and advances to `[a+1 .. b)`. -/
theorem listMatchOpt_pop_slice {S : List (Option (BitVec 32))} {hd : BitVec 32}
    {tl : List (BitVec 32)} {a b : Nat} {val : BitVec 32}
    (hM : ListMatchOpt (hd :: tl) ((S.drop a).take (b - a)))
    (hab : a ≤ b) (ha : S[a]? = some (some val)) :
    hd = val ∧ a + 1 ≤ b ∧ ListMatchOpt tl ((S.drop (a + 1)).take (b - (a + 1))) := by
  have hLen := listMatchOpt_length hM
  simp only [List.length_cons, List.length_take, List.length_drop] at hLen
  have habLt : a < b := by omega
  have hDrop : S.drop a = some val :: S.drop (a + 1) := by
    have hlt : a < S.length := by
      exact Nat.lt_of_not_ge fun hge => by
        rw [List.getElem?_eq_none hge] at ha
        cases ha
    rw [List.drop_eq_getElem_cons hlt]
    have hEq := List.getElem?_eq_getElem hlt
    rw [hEq] at ha
    exact congrArg (fun x => x :: S.drop (a + 1)) (Option.some.inj ha)
  have hTake : (S.drop a).take (b - a) =
      some val :: (S.drop (a + 1)).take (b - (a + 1)) := by
    rw [hDrop, show b - a = (b - (a + 1)) + 1 by omega, List.take_succ_cons]
  rw [hTake] at hM
  exact ⟨hM.1, habLt, hM.2⟩

/-! ## 3. Closed-Form `ioOfTrace` Reductions for Core 0 & Core 1 Stages -/

theorem ioOfTrace_c0Cneg (fSign : BitVec 32) :
    ioOfTrace (c0CnegTrace fSign) = [.fifoPop ⟨0, by decide⟩ fSign] := by
  simp only [c0CnegTrace, ioOfTrace_cons, ioOfTrace_pureOffs, isCommOp, ↓reduceIte]

theorem ioOfTrace_c0PackOutHalt (ws : List (BitVec 32)) (hw : ws.length = 8) :
    ioOfTrace (c0PackOutHaltTrace ws) =
      ws.map (.fifoPush ⟨2, by decide⟩) ++ [.fifoPushAny ⟨3, by decide⟩, .halt] := by
  simp only [c0PackOutHaltTrace, ioOfTrace_append, ioOfTrace_pureOffs,
    ioOfTrace_fifoPush2x _ _ ws hw, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.append_nil]

theorem ioOfTrace_c0StartPopFwd (rs : List (BitVec 32)) (cmdHi cmdLo : BitVec 32)
    (hr : rs.length = 8) :
    ioOfTrace (c0StartPopFwdTrace rs cmdHi cmdLo) =
      rs.map (.fifoPop ⟨0, by decide⟩) ++
      rs.map (.fifoPush ⟨1, by decide⟩) ++
      [.fifoPop ⟨0, by decide⟩ cmdHi, .fifoPop ⟨0, by decide⟩ cmdLo] := by
  simp only [c0StartPopFwdTrace, ioOfTrace_append, ioOfTrace_fifoPop2x _ _ rs hr,
    ioOfTrace_fifoPush2x _ _ rs hr, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.append_assoc]

theorem ioOfTrace_c0InitTail (eInit x2 : List (BitVec 32))
    (he : eInit.length = 8) (hx : x2.length = 8) :
    ioOfTrace (c0InitTailTrace eInit x2) =
      eInit.map (.fifoPush ⟨2, by decide⟩) ++
      [.evWait 1#32, .evClr 1#24] ++
      x2.map (.fifoPop ⟨2, by decide⟩) := by
  simp only [c0InitTailTrace, ioOfTrace_append, ioOfTrace_fifoPush2x _ _ eInit he,
    ioOfTrace_fifoPop2x _ _ x2 hx, ioOfTrace_waitEv, ioOfTrace_cons, ioOfTrace_nil, isCommOp,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc]
  rfl

theorem ioOfTrace_c0Phase4Prep (inv2 : List (BitVec 32)) (hi : inv2.length = 8) :
    ioOfTrace (c0Phase4PrepTrace inv2) = inv2.map (.fifoPop ⟨0, by decide⟩) := by
  simp only [c0Phase4PrepTrace, ioOfTrace_append, ioOfTrace_pureOffs,
    ioOfTrace_fifoPop2x _ _ inv2 hi, List.nil_append, List.append_nil]

theorem ioOfTrace_c0Phase5Mid (zInv : List (BitVec 32)) (hz : zInv.length = 8) :
    ioOfTrace (c0Phase5MidTrace zInv) = zInv.map (.fifoPush ⟨1, by decide⟩) := by
  simp only [c0Phase5MidTrace, ioOfTrace_append, ioOfTrace_fifoPush2x _ _ zInv hz,
    ioOfTrace_feMulMem, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil]

theorem ioOfTrace_c0Phase5PopY (yIn : List (BitVec 32)) (hy : yIn.length = 8) :
    ioOfTrace (c0Phase5PopYTrace yIn) = yIn.map (.fifoPop ⟨0, by decide⟩) := by
  simp only [c0Phase5PopYTrace, ioOfTrace_append, ioOfTrace_fifoPop2x _ _ yIn hy,
    ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte, List.nil_append]

theorem ioOfTrace_c0LoopW0 (x0 : List (BitVec 32)) (hx : x0.length = 8) :
    ioOfTrace (c0LoopW0Trace x0) = (rot7f x0).map (.fifoPush ⟨2, by decide⟩) := by
  simp only [c0LoopW0Trace, ioOfTrace_append, ioOfTrace_fifoPush7f2x _ _ x0 hx,
    ioOfTrace_feSqr, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil]

theorem ioOfTrace_c0LoopW1W2 (h' t1 f' : List (BitVec 32)) (cmdHi cmdLo : BitVec 32)
    (hh : h'.length = 8) (ht : t1.length = 8) (hf : f'.length = 8) :
    ioOfTrace (c0LoopW1W2Trace h' t1 f' cmdHi cmdLo) =
      h'.map (.fifoPush ⟨1, by decide⟩) ++
      t1.map (.fifoPush ⟨2, by decide⟩) ++
      f'.map (.fifoPop ⟨0, by decide⟩) ++
      [.fifoPop ⟨0, by decide⟩ cmdHi, .fifoPop ⟨0, by decide⟩ cmdLo] := by
  simp only [c0LoopW1W2Trace, ioOfTrace_append, ioOfTrace_fifoPush2x _ _ h' hh,
    ioOfTrace_fifoPush2x _ _ t1 ht, ioOfTrace_fifoPop2x _ _ f' hf, ioOfTrace_feMulMem,
    ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_assoc]

theorem ioOfTrace_c0LoopW4 (fH eH : List (BitVec 32)) (hf : fH.length = 8) (he : eH.length = 8) :
    ioOfTrace (c0LoopW4Trace fH eH) =
      [.evWait 1#32, .evClr 1#24] ++
      fH.map (.fifoPop ⟨2, by decide⟩) ++
      eH.map (.fifoPush ⟨2, by decide⟩) ++
      [.evSet 16#24] := by
  simp only [c0LoopW4Trace, ioOfTrace_append, ioOfTrace_waitEv, ioOfTrace_fifoPop2x _ _ fH hf,
    ioOfTrace_fifoPush2x _ _ eH he, ioOfTrace_feMulMem, ioOfTrace_cons, ioOfTrace_nil, isCommOp,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc]
  rfl

theorem ioOfTrace_c0MaddLoTail (fL : List (BitVec 32)) (hf : fL.length = 8) :
    ioOfTrace (c0MaddLoTailTrace fL) =
      [.evWait 1#32, .evClr 1#24] ++
      fL.map (.fifoPop ⟨2, by decide⟩) ++
      [.evSet 16#24] := by
  simp only [c0MaddLoTailTrace, ioOfTrace_append, ioOfTrace_waitEv,
    ioOfTrace_feMulFifo 0 fL hf, ioOfTrace_cons, ioOfTrace_nil, isCommOp,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc]
  rfl

private theorem ioOfTrace_c1OddAdjust : ioOfTrace c1OddAdjustTrace = [] := by
  simp only [c1OddAdjustTrace, ioOfTrace_pureOffs]

private theorem ioOfTrace_c1GetBothCmds : ioOfTrace c1GetBothCmdsTrace = [] := by
  simp only [c1GetBothCmdsTrace, ioOfTrace_pureOffs]

theorem ioOfTrace_c1StartOddCmds (rs : List (BitVec 32)) (cmdHi cmdLo : BitVec 32)
    (hr : rs.length = 8) :
    ioOfTrace (c1StartOddCmdsTrace rs cmdHi cmdLo) =
      rs.map (.fifoPop ⟨1, by decide⟩) ++
      [.fifoPush ⟨0, by decide⟩ cmdHi, .fifoPush ⟨0, by decide⟩ cmdLo,
       .fifoPush ⟨3, by decide⟩ cmdLo] := by
  simp only [c1StartOddCmdsTrace, ioOfTrace_append, ioOfTrace_fifoPop2x _ _ rs hr,
    ioOfTrace_c1OddAdjust, ioOfTrace_c1GetBothCmds, ioOfTrace_cons, ioOfTrace_nil, isCommOp,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc]

theorem ioOfTrace_c1InitTail (hInit y2 : List (BitVec 32))
    (hh : hInit.length = 8) (hy : y2.length = 8) :
    ioOfTrace (c1InitTailTrace hInit y2) =
      hInit.map (.fifoPush ⟨3, by decide⟩) ++
      [.evWait 2#32, .evClr 2#24] ++
      y2.map (.fifoPop ⟨3, by decide⟩) := by
  simp only [c1InitTailTrace, ioOfTrace_append, ioOfTrace_fifoPush2x _ _ hInit hh,
    ioOfTrace_fifoPop2x _ _ y2 hy, ioOfTrace_waitEv, ioOfTrace_cons, ioOfTrace_nil, isCommOp,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc]
  rfl

theorem ioOfTrace_c1Phase4Prep (zf : List (BitVec 32)) (hz : zf.length = 8) :
    ioOfTrace (c1Phase4PrepTrace zf) = zf.map (.fifoPop ⟨1, by decide⟩) := by
  simp only [c1Phase4PrepTrace, ioOfTrace_append, ioOfTrace_pureOffs,
    ioOfTrace_fifoPop2x _ _ zf hz, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.append_nil]

theorem ioOfTrace_c1SgCpy : ioOfTrace c1SgCpyTrace = [] := by
  simp only [c1SgCpyTrace, ioOfTrace_pureOffs]

theorem ioOfTrace_c1Phase5 (zInv yOut : List (BitVec 32)) (hz : zInv.length = 8) :
    ioOfTrace (c1Phase5Trace zInv yOut) =
      zInv.map (.fifoPop ⟨1, by decide⟩) ++
      yOut.map (.fifoPush ⟨0, by decide⟩) := by
  have hPushLoop : ∀ ws, ioOfTrace (fifoPushCLoopTrace 0x06f0 ⟨0, by decide⟩ ws) =
      ws.map (.fifoPush ⟨0, by decide⟩) := by
    intro ws
    induction ws with
    | nil => rfl
    | cons _ _ ih =>
      simp only [fifoPushCLoopTrace, ioOfTrace_cons, isCommOp, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, List.cons_append, List.map_cons, ih]
  simp only [c1Phase5Trace, ioOfTrace_append, ioOfTrace_fifoPop2x _ _ zInv hz,
    ioOfTrace_feMulMem, hPushLoop, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.append_nil]

theorem ioOfTrace_c1LoopW0 (y0 : List (BitVec 32)) (hy : y0.length = 8) :
    ioOfTrace (c1LoopW0Trace y0) = (rot7f y0).map (.fifoPush ⟨3, by decide⟩) := by
  simp only [c1LoopW0Trace, ioOfTrace_append, ioOfTrace_fifoPush7f2x _ _ y0 hy,
    ioOfTrace_feSqr, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil]

theorem ioOfTrace_c1LoopW1 (h' g' : List (BitVec 32)) (cmdHi cmdLo : BitVec 32)
    (hh : h'.length = 8) (hg : g'.length = 8) :
    ioOfTrace (c1LoopW1Trace h' g' cmdHi cmdLo) =
      h'.map (.fifoPop ⟨1, by decide⟩) ++
      (rot7f g').map (.fifoPush ⟨3, by decide⟩) ++
      [.fifoPush ⟨1, by decide⟩ cmdHi, .fifoPush ⟨1, by decide⟩ cmdLo] := by
  simp only [c1LoopW1Trace, ioOfTrace_append, ioOfTrace_fifoPop2x _ _ h' hh,
    ioOfTrace_fifoPush7f2x _ _ g' hg, ioOfTrace_c1GetBothCmds, ioOfTrace_feMulMem,
    ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_assoc]

theorem ioOfTrace_c1LoopW2 (f' z1 : List (BitVec 32)) (cmdHi cmdLo : BitVec 32)
    (hf : f'.length = 8) (hz : z1.length = 8) :
    ioOfTrace (c1LoopW2Trace f' z1 cmdHi cmdLo) =
      [.evWait 4#32, .evClr 4#24] ++
      f'.map (.fifoPop ⟨3, by decide⟩) ++
      [.fifoPush ⟨0, by decide⟩ cmdHi, .fifoPush ⟨0, by decide⟩ cmdLo] ++
      (rot7f z1).map (.fifoPush ⟨3, by decide⟩) ++
      [.evSet 8#24] := by
  simp only [c1LoopW2Trace, ioOfTrace_append, ioOfTrace_waitEv, ioOfTrace_feMulFifo 1 f' hf,
    ioOfTrace_fifoPush7f2x _ _ z1 hz, ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, List.append_assoc]
  rfl

theorem ioOfTrace_c1LoopW4 (gH hH : List (BitVec 32)) (hg : gH.length = 8) (hh : hH.length = 8) :
    ioOfTrace (c1LoopW4Trace gH hH) =
      [.evWait 4#32, .evClr 4#24] ++
      gH.map (.fifoPop ⟨3, by decide⟩) ++
      hH.map (.fifoPush ⟨3, by decide⟩) ++
      [.evSet 2#24] := by
  simp only [c1LoopW4Trace, ioOfTrace_append, ioOfTrace_waitEv, ioOfTrace_fifoPop2x _ _ gH hg,
    ioOfTrace_fifoPush2x _ _ hH hh, ioOfTrace_feMulMem, ioOfTrace_cons, ioOfTrace_nil, isCommOp,
    Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.append_assoc]
  rfl

theorem ioOfTrace_c1MaddLoTail (gL : List (BitVec 32)) (hg : gL.length = 8) :
    ioOfTrace (c1MaddLoTailTrace gL) =
      [.evWait 4#32, .evClr 4#24] ++
      gL.map (.fifoPop ⟨3, by decide⟩) ++
      [.evSet 2#24] := by
  simp only [c1MaddLoTailTrace, ioOfTrace_append, ioOfTrace_waitEv, ioOfTrace_feMulFifo 1 gL hg,
    ioOfTrace_cons, ioOfTrace_nil, isCommOp, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_assoc]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
