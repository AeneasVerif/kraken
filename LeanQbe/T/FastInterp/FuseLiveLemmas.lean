/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.FuseLive
public import LeanQbe.T.FastInterp.ProgClosed
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.AVMFrameLemmas
import LeanQbe.T.Logic.FrameCalc.FcFields
meta import LeanQbe.T.Logic.FrameCalc.FcFields

/-!
# Shared Liveness, Slice & Frame-Agreement Lemmas (`LeanQbe.T.FastInterp.FuseLiveLemmas`)

Provides the structural quantifier, slice-extraction, closure, and `FrameAgree` lemmas over
`FuseLive` shared by `CallBankLiveLemmas` and the verified macro-kernel proofs (`KernelProofBase`,
`Leb128KernelLemmas`, `LimbAddKernelLemmas`, `MemBitKernel*`, `ScanKernel*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Bounded Quantifiers & Slice Helpers -/

public theorem allBelow_iff (n : Nat) (p : Nat → Bool) :
    allBelow n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero =>
    change true = true ↔ _
    exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | succ k ih =>
    change (allBelow k p && p k) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · intro ⟨hk, hp⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hk i hlt
      · exact hp
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

public theorem rangeAll_iff (base count : Nat) (p : Nat → Bool) :
    rangeAll base count p = true ↔ ∀ i, base ≤ i → i < base + count → p i = true := by
  induction count generalizing base with
  | zero =>
    change true = true ↔ _
    exact ⟨fun _ i h1 h2 => by omega, fun _ => rfl⟩
  | succ k ih =>
    change (p base && rangeAll (base + 1) k p) = true ↔ _
    rw [Bool.and_eq_true, ih (base + 1)]
    constructor
    · intro ⟨hb, hr⟩ i h1 h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hb
      · exact hr i hlt (by omega)
    · intro h
      exact ⟨h base (Nat.le_refl _) (by omega),
        fun i h1 h2 => h i (by omega) (by omega)⟩

public theorem inRange_iff (base count v : Nat) :
    inRange base count v = true ↔ base ≤ v ∧ v < base + count := by
  simp [inRange, Bool.and_eq_true, decide_eq_true_eq]

public theorem extractSlice_size (code : Array Instr) (fn : FnInfo) :
    (extractSlice code fn).size = fn.codeLen.toNat := by
  simp [extractSlice]

public theorem extractSlice_get {code : Array Instr} {fn : FnInfo} {k : Nat}
    (hk : k < fn.codeLen.toNat) :
    (extractSlice code fn)[k]'(by simpa [extractSlice_size] using hk) =
      code.getD (fn.entry.toNat + k) .trap := by
  simp [extractSlice]

public theorem wfRange_get {code : Array Instr} {fns : Array FnInfo} {fn : FnInfo} :
    ∀ start count k, wfRange code fns fn start count = true → k < count →
      ∃ ins, code[start + k]? = some ins ∧ ins.wf fns fn = true := by
  intro start count
  induction count generalizing start with
  | zero => intro _ _ hk; cases hk
  | succ m ih =>
    intro k hwf hk
    dsimp only [wfRange] at hwf
    cases hget : code[start]? with
    | none => rw [hget] at hwf; cases hwf
    | some ins0 =>
      rw [hget] at hwf; dsimp only at hwf
      simp only [Bool.and_eq_true] at hwf
      cases k with
      | zero =>
        refine ⟨ins0, ?_, hwf.1⟩
        simpa [Nat.add_zero] using hget
      | succ k' =>
        obtain ⟨ins, h1, h2⟩ := ih (start + 1) k' hwf.2 (by omega)
        refine ⟨ins, ?_, h2⟩
        have hadd : start + 1 + k' = start + (k' + 1) := by omega
        rwa [← hadd]

public theorem isTerm_eq_isTerminator (ins : Instr) :
    isTerm ins = ins.isTerminator := by
  cases ins <;> rfl

public theorem progClosed_eq_closed (P : Prog) :
    progClosed P = P.closed := by
  dsimp only [progClosed, Prog.closed]
  have hfn : (fnClosed P.code) = (FnInfo.closed P.code) := by
    funext fn
    dsimp only [fnClosed, FnInfo.closed]
    cases P.code[fn.entry.toNat + fn.codeLen.toNat - 1]? with
    | none => rfl
    | some ins => exact isTerm_eq_isTerminator ins
  rw [hfn]

/-! ## 2. Frame Agreement (`FrameAgree`) -/

@[expose] public def FrameAgree (ns : Nat) (row : Array Bool) (f f' : List UInt64) : Prop :=
  f.length = ns ∧ f'.length = ns ∧ row.size = ns ∧
    ∀ v, v < ns → row.getD v false = true → f.getD v 0 = f'.getD v 0

fc_fields FrameAgree => f_len, f'_len, row_sz, agree

public theorem frameAgree_get {ns : Nat} {row : Array Bool} {f f' : List UInt64}
    (ha : FrameAgree ns row f f') {s : Slot} (hs : s.toNat < ns)
    (hl : row.getD s.toNat false = true) :
    AVM.frameGet f s = AVM.frameGet f' s :=
  ha.agree s.toNat hs hl

public theorem frameAgree_readSlice {ns : Nat} {row : Array Bool} {f f' : List UInt64}
    (ha : FrameAgree ns row f f') : ∀ (base count : Nat),
    base + count ≤ ns →
    rangeAll base count (fun u => row.getD u false) = true →
    AVM.readSlice f base count = AVM.readSlice f' base count := by
  intro base count
  induction count generalizing base with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro hle hr
    change (row.getD base false && rangeAll (base + 1) m (fun u => row.getD u false)) = true at hr
    obtain ⟨hr1, hr2⟩ := Bool.and_eq_true _ _ |>.mp hr
    simp only [AVM.readSlice]
    congr 1
    · exact ha.agree base (by omega) hr1
    · exact ih (base + 1) (by omega) hr2

public theorem frameAgree_set_both {ns : Nat} {row row' : Array Bool} {f f' : List UInt64}
    (ha : FrameAgree ns row f f') (hrow' : row'.size = ns)
    {d : Slot} (hd : d.toNat < ns) (x : UInt64)
    (hstep : ∀ v, v < ns → row'.getD v false = true → v ≠ d.toNat → row.getD v false = true) :
    FrameAgree ns row' (AVM.frameSet f d x) (AVM.frameSet f' d x) := by
  refine ⟨by simpa [AVM.frameSet] using ha.f_len, by simpa [AVM.frameSet] using ha.f'_len,
    hrow', ?_⟩
  intro v hv hr'
  simp only [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hdv : d.toNat = v
  · have hl1 : d.toNat < f.length := by rw [ha.f_len]; exact hd
    have hl2 : d.toNat < f'.length := by rw [ha.f'_len]; exact hd
    rw [← hdv]; simp [hl1, hl2]
  · rw [ite_eq_right_iff.mpr (fun heq => absurd heq hdv),
      ite_eq_right_iff.mpr (fun heq => absurd heq hdv)]
    have hl := ha.agree v hv (hstep v hv hr' (Ne.symm hdv))
    simpa [List.getD_eq_getElem?_getD] using hl

public theorem frameAgree_set_left_dead {ns : Nat} {row row' : Array Bool} {f f' : List UInt64}
    (ha : FrameAgree ns row f f') (hrow' : row'.size = ns)
    {d : Slot} (x : UInt64)
    (hstep : ∀ v, v < ns → row'.getD v false = true → v ≠ d.toNat ∧ row.getD v false = true) :
    FrameAgree ns row' (AVM.frameSet f d x) f' := by
  refine ⟨by simpa [AVM.frameSet] using ha.f_len, ha.f'_len, hrow', ?_⟩
  intro v hv hr'
  have ⟨hne, hr⟩ := hstep v hv hr'
  simp only [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [ite_eq_right_iff.mpr (fun heq => absurd heq (Ne.symm hne))]
  simpa [List.getD_eq_getElem?_getD] using ha.agree v hv hr

public theorem frameAgree_mono {ns : Nat} {row row' : Array Bool} {f f' : List UInt64}
    (ha : FrameAgree ns row f f') (hrow' : row'.size = ns)
    (hsub : ∀ v, v < ns → row'.getD v false = true → row.getD v false = true) :
    FrameAgree ns row' f f' :=
  ⟨ha.f_len, ha.f'_len, hrow', fun v hv hr' => ha.agree v hv (hsub v hv hr')⟩

public theorem frameAgree_writeSlice_both {ns : Nat} {row row' : Array Bool}
    (f f' : List UInt64) (base : Nat) (res : List UInt64)
    (ha : FrameAgree ns row f f') (hrow' : row'.size = ns) (hle : base + res.length ≤ ns)
    (hstep : ∀ v, v < ns → row'.getD v false = true → ¬(base ≤ v ∧ v < base + res.length) →
      row.getD v false = true) :
    FrameAgree ns row' (AVM.writeSlice f base res) (AVM.writeSlice f' base res) := by
  refine ⟨by rw [writeSlice_length]; exact ha.f_len, by rw [writeSlice_length]; exact ha.f'_len,
    hrow', ?_⟩
  intro v hv hr'
  by_cases hin : base ≤ v ∧ v < base + res.length
  · exact writeSlice_getD_in_eq res f f' base ns v ha.f_len ha.f'_len hle hin.1 hin.2
  · have hout : v < base ∨ base + res.length ≤ v := by omega
    rw [writeSlice_getD_out res f base v hout, writeSlice_getD_out res f' base v hout]
    exact ha.agree v hv (hstep v hv hr' hin)

end LeanQbe.T.FastInterp
