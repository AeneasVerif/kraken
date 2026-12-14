/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe

/-!
# Shared AVM Frame & Slice Lemmas (`LeanQbe.T.FastInterp.AVMFrameLemmas`)

Provides canonical, leaf-level (`Descr`-only, `ByteArrayLE`-free) `@[grind =]` / `@[grind →]` rules
and stepping tactics (`avm_frame_grind`, `avm_fuse_step`) eliminating cross-file helper
duplication across `EnvRelLemmas`, `FrameLemmas`, `FuseLiveLemmas`, `FuseStepLemmas`,
`FuseChunkLemmas`, `VMLemmas`, `SlotAllocLemmas`, `CleanJmpLemmas`, and `LimbKernel*Lemmas`:

* Canonical `@[grind =]` read-over-write and length rules for `AVM.frameGet`, `AVM.frameSet`,
  `AVM.writeSlice`, `AVM.readSlice`, and `AVM.initFrame`.
* Generic `AVM.run` / `AVM.step` / `AVM.dstep` step-chaining and frame-length helpers.
* `avm_fuse_step` tactic automating `AVM.step` / `AVM.dstep` stepping and read-over-write cleanup.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

public section

/-! ## 1. `UInt64` Full-Mask & `Slot` Injectivity Rules -/

@[grind =] public theorem u64_and_allOnes_eq (x : UInt64) : x &&& 0xffffffffffffffff = x := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_and,
    show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 from rfl]
  exact BitVec.and_allOnes

public theorem slot_toNat_ne_of_ne {s1 s2 : Slot} (h : s1 ≠ s2) :
    s1.toNat ≠ s2.toNat :=
  fun heq => h (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))

grind_pattern slot_toNat_ne_of_ne => s1.toNat, s2.toNat

@[grind →] public theorem slot_ne_of_toNat_ne {s1 s2 : Slot} (h : s1.toNat ≠ s2.toNat) :
    s1 ≠ s2 :=
  fun heq => h (congrArg UInt16.toNat heq)

public theorem frameGet_eq_getD (f : List UInt64) (s : Slot) :
    AVM.frameGet f s = f.getD s.toNat 0 := rfl

public theorem frameGet_of_getElem? {f : List UInt64} {s : Slot} {v : UInt64}
    (h : f[s.toNat]? = some v) : AVM.frameGet f s = v := by
  dsimp only [AVM.frameGet, List.getD]; rw [h]; rfl

@[grind =] public theorem frameSet_length (f : List UInt64) (s : Slot) (v : UInt64) :
    (AVM.frameSet f s v).length = f.length :=
  List.length_set

@[grind =] public theorem frameGet_frameSet_self {f : List UInt64} {s : Slot} (v : UInt64)
    (hs : s.toNat < f.length) :
    AVM.frameGet (AVM.frameSet f s v) s = v := by
  simp [AVM.frameGet, AVM.frameSet, List.getD_eq_getElem?_getD, hs]

@[grind =] public theorem frameGet_frameSet_ne {f : List UInt64} {s1 s2 : Slot} (v : UInt64)
    (hne : s1.toNat ≠ s2.toNat) :
    AVM.frameGet (AVM.frameSet f s1 v) s2 = AVM.frameGet f s2 := by
  simp [AVM.frameGet, AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

@[grind =] public theorem frameGet_set_ne (f : List UInt64) {d s : Slot} (hne : s ≠ d)
    (x : UInt64) :
    AVM.frameGet (AVM.frameSet f d x) s = AVM.frameGet f s :=
  frameGet_frameSet_ne x (slot_toNat_ne_of_ne hne.symm)

@[grind =] public theorem frameSet_getD_eq {f : List UInt64} {d : Slot} (hd : d.toNat < f.length)
    (x : UInt64) :
    (AVM.frameSet f d x).getD d.toNat 0 = x :=
  frameGet_frameSet_self x hd

@[grind =] public theorem frameSet_getD_ne (f : List UInt64) (d : Slot) (x : UInt64) {v : Nat}
    (hne : v ≠ d.toNat) :
    (AVM.frameSet f d x).getD v 0 = f.getD v 0 := by
  simp [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]

@[grind =] public theorem frameSet_getElem?_self {f : List UInt64} {d : Slot} (x : UInt64)
    (hd : d.toNat < f.length) :
    (AVM.frameSet f d x)[d.toNat]? = some x :=
  List.getElem?_set_self hd

@[grind =] public theorem frameSet_getElem?_ne (f : List UInt64) (d : Slot) (x : UInt64) {v : Nat}
    (hne : d.toNat ≠ v) :
    (AVM.frameSet f d x)[v]? = f[v]? :=
  List.getElem?_set_ne hne

public theorem list_getD_eq_frameGet (f : List UInt64) (s : Slot) {v : Nat}
    (heq : v = s.toNat) : f.getD v 0 = AVM.frameGet f s := by
  subst heq; rfl

/-! ## 3. Canonical `AVM.writeSlice`, `AVM.readSlice`, and `AVM.initFrame` Rules -/

@[grind =] public theorem writeSlice_length (f : List UInt64) (base : Nat) (xs : List UInt64) :
    (AVM.writeSlice f base xs).length = f.length := by
  induction xs generalizing f base with
  | nil => rfl
  | cons _ _ ih => dsimp only [AVM.writeSlice]; rw [ih, List.length_set]

@[grind =] public theorem writeSlice_getElem?_lt (f : List UInt64) (base : Nat) (xs : List UInt64)
    {j : Nat} (hj : j < base) :
    (AVM.writeSlice f base xs)[j]? = f[j]? := by
  induction xs generalizing f base with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [AVM.writeSlice]
    rw [ih _ (base + 1) (by omega), List.getElem?_set_ne (by omega)]

@[grind =] public theorem writeSlice_getElem?_ge (f : List UInt64) (base : Nat) (xs : List UInt64)
    {j : Nat} (hj : base + xs.length ≤ j) :
    (AVM.writeSlice f base xs)[j]? = f[j]? := by
  induction xs generalizing f base with
  | nil => rfl
  | cons _ xs ih =>
    dsimp only [AVM.writeSlice]
    simp only [List.length_cons] at hj
    rw [ih _ (base + 1) (by omega), List.getElem?_set_ne (by omega)]

@[grind =] public theorem writeSlice_getElem?_in (f : List UInt64) (base : Nat) (xs : List UInt64)
    (hbd : base + xs.length ≤ f.length) {k : Nat} (hk : k < xs.length) :
    (AVM.writeSlice f base xs)[base + k]? = xs[k]? := by
  induction xs generalizing f base k with
  | nil => cases hk
  | cons x xs ih =>
    dsimp only [AVM.writeSlice]
    simp only [List.length_cons] at hbd hk
    cases k with
    | zero =>
      rw [show base + 0 = base by omega, writeSlice_getElem?_lt _ (base + 1) xs (by omega),
        List.getElem?_set_self (by omega)]
      rfl
    | succ k' =>
      rw [show base + (k' + 1) = (base + 1) + k' by omega,
        ih (f.set base x) (base + 1) (by rw [List.length_set]; omega) (by omega)]
      rfl

public theorem writeSlice_getElem?_sub (f : List UInt64) (base : Nat) (xs : List UInt64)
    (hbd : base + xs.length ≤ f.length) {j : Nat} (hlo : base ≤ j) (hhi : j < base + xs.length) :
    (AVM.writeSlice f base xs)[j]? = xs[j - base]? := by
  have h := writeSlice_getElem?_in f base xs hbd (k := j - base) (by omega)
  rwa [show base + (j - base) = j by omega] at h

@[grind =] public theorem writeSlice_getD_lt (xs : List UInt64) (b : Nat) (ys : List UInt64)
    {u : Nat} (hu : u < b) :
    (AVM.writeSlice xs b ys).getD u 0 = xs.getD u 0 := by
  simp only [List.getD_eq_getElem?_getD, writeSlice_getElem?_lt xs b ys hu]

@[grind =] public theorem writeSlice_getD_ge (xs : List UInt64) (b : Nat) (ys : List UInt64)
    {u : Nat} (hu : b + ys.length ≤ u) :
    (AVM.writeSlice xs b ys).getD u 0 = xs.getD u 0 := by
  simp only [List.getD_eq_getElem?_getD, writeSlice_getElem?_ge xs b ys hu]

public theorem writeSlice_getD_out (ys xs : List UInt64) (b u : Nat)
    (hout : u < b ∨ b + ys.length ≤ u) :
    (AVM.writeSlice xs b ys).getD u 0 = xs.getD u 0 := by
  rcases hout with hlt | hge
  · exact writeSlice_getD_lt xs b ys hlt
  · exact writeSlice_getD_ge xs b ys hge

public theorem writeSlice_getD_in (ys xs : List UInt64) (b i : Nat)
    (hle : b + ys.length ≤ xs.length) (hi : i < ys.length) :
    (AVM.writeSlice xs b ys).getD (b + i) 0 = ys[i]'hi := by
  simp only [List.getD_eq_getElem?_getD, writeSlice_getElem?_in xs b ys hle hi,
    List.getElem?_eq_getElem hi, Option.getD_some]

public theorem writeSlice_getD_in_eq (ys xs xs' : List UInt64) (b ns u : Nat)
    (hl1 : xs.length = ns) (hl2 : xs'.length = ns) (hle : b + ys.length ≤ ns)
    (hlo : b ≤ u) (hhi : u < b + ys.length) :
    (AVM.writeSlice xs b ys).getD u 0 = (AVM.writeSlice xs' b ys).getD u 0 := by
  have hu : u = b + (u - b) := by omega
  have hi : u - b < ys.length := by omega
  rw [hu, writeSlice_getD_in ys xs b (u - b) (hl1 ▸ hle) hi,
    writeSlice_getD_in ys xs' b (u - b) (hl2 ▸ hle) hi]

@[grind =] public theorem readSlice_length (f : List UInt64) (base k : Nat) :
    (AVM.readSlice f base k).length = k := by
  induction k generalizing base with
  | zero => rfl
  | succ _ ih => dsimp only [AVM.readSlice, List.length_cons]; rw [ih]

public theorem readSlice_eq_of_getElem? (f : List UInt64) (base : Nat) :
    {xs : List UInt64} →
    (∀ k, k < xs.length → f[base + k]? = xs[k]?) →
    AVM.readSlice f base xs.length = xs
  | [], _ => rfl
  | x :: xs, h => by
    dsimp only [List.length_cons, AVM.readSlice]
    have h0 := h 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero] at h0
    have hd : f.getD base 0 = x := by dsimp only [List.getD]; rw [h0]; rfl
    rw [hd, readSlice_eq_of_getElem? f (base + 1) (fun k hk => by
      have hk' := h (k + 1) (Nat.succ_lt_succ hk)
      rwa [show base + (k + 1) = (base + 1) + k by omega] at hk')]

@[grind =] public theorem readSlice_writeSlice (f : List UInt64) (base : Nat) (xs : List UInt64)
    (hbd : base + xs.length ≤ f.length) :
    AVM.readSlice (AVM.writeSlice f base xs) base xs.length = xs :=
  readSlice_eq_of_getElem? _ base fun _ hk => writeSlice_getElem?_in f base xs hbd hk

@[grind =] public theorem initFrame_length (numSlots : Nat) (args : List UInt64) :
    (AVM.initFrame numSlots args).length = numSlots := by
  dsimp only [AVM.initFrame]
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

@[grind =] public theorem initFrame_getElem?_lt (numSlots : Nat) (args : List UInt64)
    {k : Nat} (hk : k < min args.length numSlots) :
    (AVM.initFrame numSlots args)[k]? = args[k]? := by
  dsimp only [AVM.initFrame]
  have hlt : k < (args.take numSlots).length := by rw [List.length_take]; omega
  rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt (by omega)]

public theorem initFrame_getD_lt (ns : Nat) (args : List UInt64) {v : Nat} (hv : v < ns) :
    (AVM.initFrame ns args).getD v 0 = args.getD v 0 := by
  simp only [AVM.initFrame, List.getD_eq_getElem?_getD]
  by_cases hlt : v < args.length
  · rw [List.getElem?_append_left (by simp [List.length_take]; omega), List.getElem?_take_of_lt hv]
  · rw [List.getElem?_append_right (by simp [List.length_take]; omega),
      List.getElem?_eq_none (by omega : args.length ≤ v),
      List.getElem?_replicate_of_lt (by simp [List.length_take]; omega)]; rfl

public theorem initFrame_eq_writeSlice_zero (numSlots : Nat) (args : List UInt64)
    (hle : args.length ≤ numSlots) :
    AVM.initFrame numSlots args = AVM.writeSlice (AVM.initFrame numSlots []) 0 args := by
  have hlen : (AVM.initFrame numSlots []).length = numSlots := initFrame_length numSlots []
  apply List.ext_getElem (by rw [initFrame_length, writeSlice_length, hlen])
  intro j hj1 hj2
  have hj : j < numSlots := by simpa [initFrame_length] using hj1
  rw [← Option.some.injEq, ← List.getElem?_eq_getElem hj1, ← List.getElem?_eq_getElem hj2]
  by_cases hja : j < args.length
  · rw [initFrame_getElem?_lt numSlots args (by omega),
      writeSlice_getElem?_sub _ 0 args (by rw [hlen]; omega) (Nat.zero_le j) (by omega),
      Nat.sub_zero]
  · rw [writeSlice_getElem?_ge _ 0 args (by omega)]
    unfold AVM.initFrame
    simp only [List.take_nil, List.nil_append, List.getElem?_append, List.length_take]
    have hm2 : ¬ j < min numSlots args.length := by omega
    simp only [hm2, ↓reduceIte, List.getElem?_replicate]
    have hlt_sub : j - min numSlots args.length < numSlots - args.length := by omega
    simp [hj, hlt_sub]

/-! ## 4. Generic `AVM.run` / `AVM.step` / `AVM.dstep` Helpers -/

public theorem run_step_next {P : Prog} {s s₁ : AVM.State}
    (hstep : AVM.step P s = .next s₁) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ m_rem, n = m_rem + 1 ∧ 0 < m_rem ∧ AVM.run P m_rem s₁ = .done rs m' := by
  intro n rs m' hrun
  cases n with
  | zero => simp [AVM.run] at hrun
  | succ m =>
    simp only [AVM.run, hstep] at hrun
    have hm_pos : 0 < m := by
      cases m with
      | zero => simp [AVM.run] at hrun
      | succ _ => exact Nat.succ_pos _
    exact ⟨m, Nat.add_comm 1 m ▸ rfl, hm_pos, hrun⟩

public theorem run_step_trap {P : Prog} {s : AVM.State}
    (hstep : AVM.step P s = .trap) :
    ∀ n rs m', AVM.run P n s = .done rs m' → False := by
  intro n rs m' hrun
  cases n with
  | zero => simp [AVM.run] at hrun
  | succ m => simp [AVM.run, hstep] at hrun

public theorem avm_state_with_pc (s : AVM.State) {a : Nat} (b : Nat) {m : Mem 64} (h : a = b)
    (hm : s.mem = m) : { s with pc := a } = { s with pc := b, mem := m } := by
  cases s; dsimp only at hm; simp [h, hm]

public theorem avm_state_with_pc_frame (s : AVM.State) {a : Nat} (b : Nat)
    {f1 f2 : List UInt64} (h : a = b) (hf : f1 = f2) :
    { s with pc := a, frame := f1 } = { s with pc := b, frame := f2 } := by
  cases s; simp [h, hf]

public theorem avm_dstep_frame_length {P : Prog} {d : Descr} {s s₁ : AVM.State}
    (hnoCall : ∀ fn a r, d ≠ .call fn a r)
    (hnoCallTbl : ∀ t i a r ar rc, d ≠ .callTable t i a r ar rc)
    (hnoCallInd : ∀ p a r ar rc, d ≠ .callInd p a r ar rc)
    (hnoRet : ∀ r, d ≠ .ret r)
    (h : AVM.dstep P d s = .next s₁) :
    s₁.frame.length = s.frame.length := by
  cases hd : d with
  | call fn a r => exact absurd hd (hnoCall fn a r)
  | callTable t i a r ar rc => exact absurd hd (hnoCallTbl t i a r ar rc)
  | callInd p a r ar rc => exact absurd hd (hnoCallInd p a r ar rc)
  | ret r => exact absurd hd (hnoRet r)
  | br cond tgt =>
    cases cond <;> rw [hd] at h <;> dsimp only [AVM.dstep] at h <;>
      (have hf := congrArg AVM.State.frame (AVM.StepResult.next.inj h); rw [← hf])
  | _ =>
    rw [hd] at h
    dsimp only [AVM.dstep] at h
    all_goals try (split at h)
    all_goals try (split at h)
    all_goals first
      | (have hf := congrArg AVM.State.frame (AVM.StepResult.next.inj h)
         rw [← hf]
         try simp [frameSet_length])
      | cases h

/-! ## 5. `avm_frame_grind` & `avm_fuse_step` Tactics -/

fc_recipe! avmFrameGrindR := "simp only [AVM.frameGet, AVM.frameSet, List.getD_eq_getElem?_getD, \
  frameSet_length, writeSlice_length, readSlice_length, initFrame_length]; grind"
fc_recipe! avmFuseStep0R := "(try unfold AVM.step); (try dsimp only [AVM.dstep, Instr.sem]); \
  (try simp only [u64_and_allOnes_eq]); all_goals first | done | rfl | omega | grind"
fc_recipe! avmFuseStepR (ts) := "(try unfold AVM.step); \
  (try simp only [u64_and_allOnes_eq, $ts]); (try dsimp only [AVM.dstep, Instr.sem]); \
  (try simp only [u64_and_allOnes_eq, $ts]); all_goals first | done | rfl | omega | grind"

/-- Normalize `AVM.frameGet` / `AVM.frameSet` / `AVM.writeSlice` / `AVM.readSlice` /
`AVM.initFrame` goals and discharge read-over-write / dead-slot equalities via `grind`. -/
syntax (name := avmFrameGrindTac) "avm_frame_grind" : tactic

/-- Step an `AVM.step` or `AVM.dstep` equality (with optional context rewrites `[r1, ...]`),
simplifying frame lookups, `u64_and_allOnes_eq`, and PC arithmetic via `grind` / `omega`. -/
syntax (name := avmFuseStepTac) "avm_fuse_step" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

end

meta section
open Lean Elab Tactic

private def avmRunR (nm : Name) (args : Array Syntax := #[]) : TacticM Unit :=
  LeanQbe.T.FC.Ext.evalTacFrecipeImpl (mkIdent (`LeanQbe.T.FastInterp ++ nm)) args

@[tactic avmFrameGrindTac] public def evalAvmFrameGrind : Tactic := fun _ =>
  avmRunR `avmFrameGrindR

@[tactic avmFuseStepTac] public def evalAvmFuseStep : Tactic := fun s =>
  if s[1].isNone || s[1][1].getSepArgs.isEmpty then avmRunR `avmFuseStep0R
  else
    let ts := match s[1][1].reprint with
      | some r => .atom .none r.trimAscii.toString | none => s[1][1]
    avmRunR `avmFuseStepR #[ts]

end

end LeanQbe.T.FastInterp
