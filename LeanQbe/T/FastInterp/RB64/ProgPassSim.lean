/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Live

/-!
# Shared L3 Whole-Program Simulation Combinator (`LeanQbe.T.FastInterp.RB64.ProgPassSim`)

Reusable whole-program forward simulation engine and slice-emission library natively over
`RB64.Prog` / `RB64.run` (`0` `FastInterp.Instr`/`CallBank` imports, `<= std3`, `< 2.0 MB` pub):
1. Foundational bounded-quantifier, slice-extraction, `Prog.wf`/`Prog.closed`, and `AVM`
   frame/slice lemmas shared by `RB64.SlotAllocLemmas` and downstream `RB64S-PR3` (`checkBlockOpt`).
2. Generic slice-emission builder (`FnSliceBuild`, `emitAllSlices`, `prefixSliceSize`) with
   proved `fnNames`, `fns`, `code`, `findFn`, `Prog.wf`, and `Prog.closed` preservation.
3. Parameterized whole-program simulation combinator (`ProgSimSpec`, `StepResult`, `StackRel`,
   `StateRel`, `ProgSimSpec.sim_run`, `ProgSimSpec.sim_init`) lifting single-step, 0-step stutter,
   prefix+body, or multi-step basic-block local simulation across `RB64.run`'s call/return stack.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Bounded Quantifiers, Slices, `AVM` Frame/Slice, and `Prog.wf`/`Prog.closed` Helpers -/

theorem allBelow_iff : ∀ (n : Nat) (p : Nat → Bool),
    allBelow n p = true ↔ ∀ i, i < n → p i = true
  | 0, _ => by simp [allBelow]
  | k + 1, p => by
    simp only [allBelow, Bool.and_eq_true, allBelow_iff k p]
    constructor
    · intro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

theorem rangeAll_iff : ∀ (base count : Nat) (p : Nat → Bool),
    rangeAll base count p = true ↔ ∀ i, base ≤ i → i < base + count → p i = true
  | _, 0, _ => by simp [rangeAll]; omega
  | base, k + 1, p => by
    simp only [rangeAll, Bool.and_eq_true, rangeAll_iff (base + 1) k p]
    constructor
    · intro ⟨h1, h2⟩ i hlo hhi
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · exact h1
      · exact h2 i (by omega) (by omega)
    · intro h
      exact ⟨h base (Nat.le_refl _) (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

theorem inRange_iff (base count v : Nat) :
    inRange base count v = true ↔ base ≤ v ∧ v < base + count := by
  simp [inRange]

theorem extractSlice_size (code : Array Instr) (fn : FnInfo) :
    (extractSlice code fn).size = fn.codeLen.toNat := by
  simp [extractSlice]

theorem extractSlice_getD (code : Array Instr) (fn : FnInfo) {k : Nat}
    (hk : k < fn.codeLen.toNat) (hfit : fn.entry.toNat + fn.codeLen.toNat ≤ code.size) :
    (extractSlice code fn).getD k .trap = code[fn.entry.toNat + k]'(by omega) := by
  unfold extractSlice
  have hlt : k < ((Array.range fn.codeLen.toNat).map
      fun j => code.getD (fn.entry.toNat + j) .trap).size := by simp [hk]
  simp only [Array.getD, hlt, ↓reduceDIte]
  have h2 : fn.entry.toNat + k < code.size := by omega
  simp [h2]

theorem extractSlice_getElem? (code : Array Instr) (fn : FnInfo) {k : Nat}
    (hk : k < fn.codeLen.toNat) (hfit : fn.entry.toNat + fn.codeLen.toNat ≤ code.size) :
    code[fn.entry.toNat + k]? = some ((extractSlice code fn).getD k .trap) := by
  rw [extractSlice_getD code fn hk hfit, Array.getElem?_eq_getElem (by omega)]

theorem frameSet_length (f : List UInt64) (s : Slot) (v : UInt64) :
    (AVM.frameSet f s v).length = f.length :=
  List.length_set

theorem list_getD_set_self {α : Type} (l : List α) {i : Nat} (v d : α) (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  simp [List.getD, List.getElem?_set_self hi]

theorem list_getD_set_ne {α : Type} (l : List α) {i j : Nat} (v d : α) (hne : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp [List.getD, List.getElem?_set_ne hne]

theorem frameGet_frameSet_self (f : List UInt64) (s : Slot) (v : UInt64)
    (hs : s.toNat < f.length) :
    AVM.frameGet (AVM.frameSet f s v) s = v :=
  list_getD_set_self f v 0 hs

theorem avm_frameGet_frameSet_ne (f : List UInt64) {s1 s2 : Slot} (v : UInt64) (hne : s1 ≠ s2) :
    AVM.frameGet (AVM.frameSet f s1 v) s2 = AVM.frameGet f s2 :=
  list_getD_set_ne f v 0 (fun h => hne (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))

theorem initFrame_length (numSlots : Nat) (args : List UInt64) :
    (AVM.initFrame numSlots args).length = numSlots := by
  simp [AVM.initFrame]; omega

theorem initFrame_getD (numSlots : Nat) (args : List UInt64) {i : Nat} (hi : i < numSlots) :
    (AVM.initFrame numSlots args).getD i 0 = args.getD i 0 := by
  unfold AVM.initFrame
  by_cases hlt : i < args.length
  · have h1 : i < (args.take numSlots).length := by simp; omega
    simp only [List.getD, List.getElem?_append_left h1, List.getElem?_take_of_lt hi]
  · have h1 : (args.take numSlots).length ≤ i := by simp; omega
    have h2 : i - (args.take numSlots).length < numSlots - args.length := by simp; omega
    simp only [List.getD, List.getElem?_append_right h1, List.getElem?_replicate, h2, ↓reduceIte,
      List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_some, Option.getD_none]

theorem readSlice_length (f : List UInt64) : ∀ (base count : Nat),
    (AVM.readSlice f base count).length = count
  | _, 0 => rfl
  | base, k + 1 => by simp [AVM.readSlice, readSlice_length f (base + 1) k]

theorem readSlice_congr {f f' : List UInt64} :
    ∀ (base base' count : Nat),
      (∀ i, i < count → f.getD (base + i) 0 = f'.getD (base' + i) 0) →
      AVM.readSlice f base count = AVM.readSlice f' base' count
  | _, _, 0, _ => rfl
  | base, base', k + 1, h => by
    simp only [AVM.readSlice]
    congr 1
    · simpa using h 0 (Nat.zero_lt_succ k)
    · exact readSlice_congr (base + 1) (base' + 1) k fun i hi => by
        have := h (i + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem writeSlice_length : ∀ (f : List UInt64) (base : Nat) (vs : List UInt64),
    (AVM.writeSlice f base vs).length = f.length
  | _, _, [] => rfl
  | f, base, v :: vs => by
    simp only [AVM.writeSlice, writeSlice_length (f.set base v) (base + 1) vs, List.length_set]

theorem writeSlice_getD_out : ∀ (f : List UInt64) (base : Nat) (vs : List UInt64) (p : Nat),
    (p < base ∨ base + vs.length ≤ p) →
    (AVM.writeSlice f base vs).getD p 0 = f.getD p 0
  | _, _, [], _, _ => rfl
  | f, base, v :: vs, p, hout => by
    simp only [AVM.writeSlice, List.length_cons] at hout ⊢
    rw [writeSlice_getD_out (f.set base v) (base + 1) vs p (by omega)]
    exact list_getD_set_ne f v 0 (by omega)

theorem writeSlice_getD_in : ∀ (f : List UInt64) (base : Nat) (vs : List UInt64) (i : Nat),
    i < vs.length → base + vs.length ≤ f.length →
    (AVM.writeSlice f base vs).getD (base + i) 0 = vs.getD i 0
  | _, _, [], i, hi, _ => absurd hi (Nat.not_lt_zero _)
  | f, base, v :: vs, 0, _, hfit => by
    simp only [AVM.writeSlice, List.length_cons, Nat.add_zero] at hfit ⊢
    rw [writeSlice_getD_out (f.set base v) (base + 1) vs base (Or.inl (by omega)),
      list_getD_set_self f v 0 (by omega)]
    rfl
  | f, base, v :: vs, i + 1, hi, hfit => by
    simp only [AVM.writeSlice, List.length_cons] at hi hfit ⊢
    have h1 := writeSlice_getD_in (f.set base v) (base + 1) vs i (by omega)
      (by rw [List.length_set]; omega)
    rw [show base + (i + 1) = (base + 1) + i by omega]
    simpa [List.getD] using h1

theorem wfRange_iff (code : Array Instr) (fns : Array FnInfo) (caller : FnInfo) :
    ∀ (start count : Nat),
      wfRange code fns caller start count = true ↔
        ∀ k, k < count → ∃ ins, code[start + k]? = some ins ∧ ins.wf fns caller = true
  | _, 0 => by simp [wfRange]
  | start, count + 1 => by
    unfold wfRange
    cases hget : code[start]? with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      obtain ⟨ins, hins, _⟩ := hall 0 (Nat.zero_lt_succ _)
      rw [Nat.add_zero, hget] at hins; cases hins
    | some ins =>
      simp only [Bool.and_eq_true, wfRange_iff code fns caller (start + 1) count]
      constructor
      · intro ⟨hw, hrest⟩ k hk
        cases k with
        | zero => exact ⟨ins, by simpa using hget, hw⟩
        | succ k' =>
          obtain ⟨ins', hins', hw'⟩ := hrest k' (Nat.lt_of_succ_lt_succ hk)
          exact ⟨ins', by rwa [show start + (k' + 1) = start + 1 + k' by omega], hw'⟩
      · intro hall
        obtain ⟨ins0, hins0, hw0⟩ := hall 0 (Nat.zero_lt_succ _)
        rw [Nat.add_zero, hget] at hins0
        have heq : ins0 = ins := Option.some.inj hins0.symm
        refine ⟨heq ▸ hw0, fun k hk => ?_⟩
        obtain ⟨ins', hins', hw'⟩ := hall (k + 1) (Nat.succ_lt_succ hk)
        exact ⟨ins', by rwa [show start + 1 + k = start + (k + 1) by omega], hw'⟩

theorem prog_wf_props {P : Prog} (hwf : P.wf = true) :
    P.fns.size = P.fnNames.size ∧
    P.code.size < 2 ^ 32 ∧
    P.fns.size < 2 ^ 32 ∧
    namesNodup P.fnNames.toList = true ∧
    ∀ (idx : Nat) (h : idx < P.fns.size),
      let fn := P.fns[idx]
      0 < fn.codeLen.toNat ∧
      fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size ∧
      fn.arity.toNat ≤ fn.numSlots.toNat ∧
      wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true := by
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.all_eq_true] at hwf
  rcases hwf with ⟨⟨⟨⟨hsz, hcsz⟩, hfsz⟩, hnd⟩, hall⟩
  refine ⟨hsz, hcsz, hfsz, hnd, fun idx h => ?_⟩
  have hf := hall idx h
  exact ⟨hf.1.1.1, hf.1.1.2, hf.1.2, hf.2⟩

theorem prog_closed_fn_of {P : Prog} (hcl : P.closed = true) {idx : Nat} (h : idx < P.fns.size) :
    FnInfo.closed P.code P.fns[idx] = true := by
  unfold Prog.closed at hcl
  exact (Array.all_eq_true.mp hcl) idx h

/-! ## 2. Reusable Slice Emission Proofs (`emitAllSlices_spec`, `wf`, `closed`) -/

private theorem prefixSliceSize_zero (builds : Array FnSliceBuild) :
    prefixSliceSize builds 0 = 0 := by
  simp [prefixSliceSize]

private theorem prefixSliceSize_succ {builds : Array FnSliceBuild} {i : Nat}
    (hi : i < builds.size) :
    prefixSliceSize builds (i + 1) = prefixSliceSize builds i + builds[i].pre.size := by
  unfold prefixSliceSize
  have h1 : builds.extract 0 (i + 1) = (builds.extract 0 i).push builds[i] := by
    apply Array.ext
    · simp only [Array.size_extract, Array.size_push, Nat.sub_zero]; omega
    · intro k hk1 hk2
      simp only [Array.getElem_extract, Nat.zero_add]
      by_cases hlt : k < i
      · rw [Array.getElem_push_lt (by simp; omega)]
        simp
      · have hk : k = i := by simp at hk1; omega
        subst k
        simp
  rw [h1, Array.foldl_push]

private theorem prefixSliceSize_all (builds : Array FnSliceBuild) :
    prefixSliceSize builds builds.size = builds.foldl (fun s b => s + b.pre.size) 0 := by
  unfold prefixSliceSize
  have h : builds.extract 0 builds.size = builds := by
    apply Array.ext <;> simp
  rw [h]

private theorem prefixSliceSize_mono {builds : Array FnSliceBuild} :
    ∀ {i j : Nat}, i ≤ j → j ≤ builds.size →
      prefixSliceSize builds i ≤ prefixSliceSize builds j := by
  intro i j hij hj
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with hEq | hlt
    · rw [hEq]; exact Nat.le_refl _
    · rw [prefixSliceSize_succ (by omega)]
      exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_add_right _ _)

theorem remapInstr_isTerminator (pcMap : Array Nat) (entry newEntry : Nat) (ins : Instr) :
    (remapInstr pcMap entry newEntry ins).isTerminator = ins.isTerminator := by
  cases ins with
  | core c => cases c <;> rfl
  | opt _ => rfl
  | amode _ => rfl
  | fbr _ => rfl

private theorem coreOp_remapTgt_wf {fns fns' : Array FnInfo} {caller caller' : FnInfo}
    {pcMap : Array Nat} {entry newEntry n preSize : Nat} {i : CoreOp}
    (hfns_sz : fns'.size = fns.size)
    (hfns_sig : ∀ k (hk : k < fns.size),
      (fns'[k]'(hfns_sz ▸ hk)).arity = fns[k].arity ∧
      (fns'[k]'(hfns_sz ▸ hk)).retCount = fns[k].retCount)
    (hns : caller'.numSlots = caller.numSlots)
    (hrc : caller'.retCount = caller.retCount)
    (hent : caller'.entry.toNat = newEntry)
    (hlen : caller'.codeLen.toNat = preSize)
    (hfit : newEntry + preSize < 2 ^ 32)
    (hwf : i.wf fns caller = true)
    (htgt : ∀ tgt, i.tgt? = some tgt →
      entry ≤ tgt.toNat ∧ tgt.toNat - entry < n ∧ pcMap.getD (tgt.toNat - entry) 0 < preSize) :
    (i.remapTgt fun tgt => UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)).wf
      fns' caller' = true := by
  have htgtOk : ∀ tgt, i.tgt? = some tgt →
      tgtInRange caller' (UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)) = true := by
    intro tgt hq
    obtain ⟨_, _, hpm⟩ := htgt tgt hq
    have hlt : newEntry + pcMap.getD (tgt.toNat - entry) 0 < 2 ^ 32 := by omega
    unfold tgtInRange FastInterp.tgtInRange
    rw [hent, hlen, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  cases i with
  | jmp tgt =>
    exact htgtOk tgt rfl
  | beqz c tgt | bnez c tgt =>
    dsimp only [CoreOp.wf, CoreOp.remapTgt] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    exact ⟨hns ▸ hwf.1, htgtOk tgt rfl⟩
  | beq a b tgt | bne a b tgt | bltu a b tgt | bgeu a b tgt =>
    dsimp only [CoreOp.wf, CoreOp.remapTgt] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    exact ⟨hns ▸ hwf.1, htgtOk tgt rfl⟩
  | bcall fnIdx argBase retBase =>
    dsimp only [CoreOp.wf, CoreOp.remapTgt] at hwf ⊢
    cases hget : fns[fnIdx.toNat]? with
    | none => simp [hget] at hwf
    | some callee =>
      have hk : fnIdx.toNat < fns.size := by
        rcases Nat.lt_or_ge fnIdx.toNat fns.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hget; cases hget
      have hcal : fns[fnIdx.toNat] = callee := by
        rw [Array.getElem?_eq_getElem hk] at hget; exact Option.some.inj hget
      have hget' : fns'[fnIdx.toNat]? = some (fns'[fnIdx.toNat]'(hfns_sz ▸ hk)) :=
        Array.getElem?_eq_getElem (hfns_sz ▸ hk)
      obtain ⟨har, hrcC⟩ := hfns_sig fnIdx.toNat hk
      rw [hget] at hwf; rw [hget']; dsimp only at hwf ⊢
      rw [har, hrcC, hcal, hns]; exact hwf
  | bret resBase =>
    dsimp only [CoreOp.wf, CoreOp.remapTgt] at hwf ⊢
    rw [hrc, hns]; exact hwf
  | trap =>
    exact hwf
  | _ =>
    dsimp only [CoreOp.wf, CoreOp.remapTgt] at hwf ⊢
    rw [hns]; exact hwf

private theorem fbrOp_remapTgt_wf {caller caller' : FnInfo}
    {pcMap : Array Nat} {entry newEntry n preSize : Nat} {i : FbrOp}
    (hns : caller'.numSlots = caller.numSlots)
    (hent : caller'.entry.toNat = newEntry)
    (hlen : caller'.codeLen.toNat = preSize)
    (hfit : newEntry + preSize < 2 ^ 32)
    (hwf : i.wf caller = true)
    (htgt : ∀ tgt, i.tgt? = some tgt →
      entry ≤ tgt.toNat ∧ tgt.toNat - entry < n ∧ pcMap.getD (tgt.toNat - entry) 0 < preSize) :
    (i.remapTgt fun tgt => UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)).wf
      caller' = true := by
  have htgtOk : ∀ tgt, i.tgt? = some tgt →
      tgtInRange caller' (UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)) = true := by
    intro tgt hq
    obtain ⟨_, _, hpm⟩ := htgt tgt hq
    have hlt : newEntry + pcMap.getD (tgt.toNat - entry) 0 < 2 ^ 32 := by omega
    unfold tgtInRange FastInterp.tgtInRange
    rw [hent, hlen, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  cases i with
  | jeqi a imm tgt | jnei a imm tgt | jtst a imm tgt | jntst a imm tgt
  | jsgt8 a tgt | jslt8 a tgt =>
    dsimp only [FbrOp.wf, FbrOp.remapTgt] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    exact ⟨hns ▸ hwf.1, htgtOk tgt rfl⟩
  | jvgt b i tgt | jvge b i tgt | incjlt b i tgt =>
    dsimp only [FbrOp.wf, FbrOp.remapTgt] at hwf ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    exact ⟨hns ▸ hwf.1, htgtOk tgt rfl⟩

theorem remapInstr_wf {fns fns' : Array FnInfo} {caller caller' : FnInfo}
    {pcMap : Array Nat} {entry newEntry n preSize : Nat} {ins : Instr}
    (hfns_sz : fns'.size = fns.size)
    (hfns_sig : ∀ k (hk : k < fns.size),
      (fns'[k]'(hfns_sz ▸ hk)).arity = fns[k].arity ∧
      (fns'[k]'(hfns_sz ▸ hk)).retCount = fns[k].retCount)
    (hns : caller'.numSlots = caller.numSlots)
    (hrc : caller'.retCount = caller.retCount)
    (hent : caller'.entry.toNat = newEntry)
    (hlen : caller'.codeLen.toNat = preSize)
    (hfit : newEntry + preSize < 2 ^ 32)
    (hwf : ins.wf fns caller = true)
    (htgt : ∀ tgt, ins.tgt? = some tgt →
      entry ≤ tgt.toNat ∧ tgt.toNat - entry < n ∧ pcMap.getD (tgt.toNat - entry) 0 < preSize) :
    (remapInstr pcMap entry newEntry ins).wf fns' caller' = true := by
  cases ins with
  | core c =>
    exact coreOp_remapTgt_wf hfns_sz hfns_sig hns hrc hent hlen hfit hwf htgt
  | opt o =>
    dsimp only [remapInstr, Instr.wf, OptOp.wf] at hwf ⊢
    rw [hns]; exact hwf
  | amode a =>
    dsimp only [remapInstr, Instr.wf, AmodeOp.wf] at hwf ⊢
    rw [hns]; exact hwf
  | fbr f =>
    exact fbrOp_remapTgt_wf hns hent hlen hfit hwf htgt

private theorem emitAllSlices_aux (fnNames : Array String) (builds : Array FnSliceBuild)
    (i newEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo)
    (callTables : Array (Array UInt32))
    (hi : i ≤ builds.size) (hcode : codeAcc.size = newEntry)
    (hent : newEntry = prefixSliceSize builds i) (hfns : fnsAcc.size = i)
    (hfns_ok : ∀ (k : Nat) (hk : k < i),
      let b := builds[k]'(Nat.lt_of_lt_of_le hk hi)
      let f := fnsAcc[k]'(hfns ▸ hk)
      f = { entry := UInt32.ofNat (prefixSliceSize builds k)
            codeLen := UInt32.ofNat b.pre.size
            arity := b.fn.arity
            retCount := b.fn.retCount
            numSlots := b.newNumSlots })
    (hcode_ok : ∀ (k : Nat) (hk : k < i) (j : Nat)
      (hj : j < (builds[k]'(Nat.lt_of_lt_of_le hk hi)).pre.size),
      let b := builds[k]'(Nat.lt_of_lt_of_le hk hi)
      codeAcc[prefixSliceSize builds k + j]? =
        some (remapInstr b.pcMap b.fn.entry.toNat (prefixSliceSize builds k) b.pre[j])) :
    let P' := emitAllSlices fnNames builds i newEntry codeAcc fnsAcc callTables
    P'.fnNames = fnNames ∧
    P'.fns.size = builds.size ∧
    P'.code.size = builds.foldl (fun s b => s + b.pre.size) 0 ∧
    (∀ (k : Nat) (hk : k < builds.size),
      P'.fns[k]? = some {
        entry := UInt32.ofNat (prefixSliceSize builds k)
        codeLen := UInt32.ofNat builds[k].pre.size
        arity := builds[k].fn.arity
        retCount := builds[k].fn.retCount
        numSlots := builds[k].newNumSlots }) ∧
    (∀ (k : Nat) (hk : k < builds.size) (j : Nat) (hj : j < builds[k].pre.size),
      P'.code[prefixSliceSize builds k + j]? =
        some (remapInstr builds[k].pcMap builds[k].fn.entry.toNat
          (prefixSliceSize builds k) builds[k].pre[j])) ∧
    P'.callTables = callTables := by
  unfold emitAllSlices
  split
  · next hlt =>
    let b := builds[i]
    let remapped := b.pre.map (remapInstr b.pcMap b.fn.entry.toNat newEntry)
    let fn' : FnInfo := {
      entry := UInt32.ofNat newEntry
      codeLen := UInt32.ofNat b.pre.size
      arity := b.fn.arity
      retCount := b.fn.retCount
      numSlots := b.newNumSlots
    }
    have hrem_sz : remapped.size = b.pre.size := Array.size_map
    refine emitAllSlices_aux fnNames builds (i + 1) (newEntry + b.pre.size)
      (codeAcc ++ remapped) (fnsAcc.push fn') callTables (by omega)
      (by rw [Array.size_append, hcode, hrem_sz])
      (by rw [prefixSliceSize_succ hlt, hent])
      (by simp [hfns]) ?_ ?_
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | hkEq
      · simpa [Array.getElem_push_lt (by omega : k < fnsAcc.size)] using hfns_ok k h1
      · subst k
        have hget : (fnsAcc.push fn')[i]'(by simp [hfns]) = fn' := by
          simpa [hfns] using (Array.getElem_push_eq (xs := fnsAcc) (x := fn'))
        rw [hget]; simp [fn', hent, b]
    · intro k hk j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | hkEq
      · have hle : prefixSliceSize builds (k + 1) ≤ prefixSliceSize builds i :=
          prefixSliceSize_mono (by omega) (by omega)
        rw [prefixSliceSize_succ (by omega)] at hle
        have hlt_c : prefixSliceSize builds k + j < codeAcc.size := by omega
        rw [Array.getElem?_append_left hlt_c]
        exact hcode_ok k h1 j hj
      · subst k
        have hge : codeAcc.size ≤ prefixSliceSize builds i + j := by omega
        rw [Array.getElem?_append_right hge]
        have hsub : prefixSliceSize builds i + j - codeAcc.size = j := by omega
        rw [hsub, Array.getElem?_eq_getElem (by rw [hrem_sz]; exact hj)]
        simp [remapped, hent, b]
  · next hge =>
    have hieq : i = builds.size := by omega
    dsimp only
    refine ⟨rfl, by omega, by rw [hcode, hent, hieq, prefixSliceSize_all], ?_, ?_, rfl⟩
    · intro k hk
      have hk' : k < i := by omega
      rw [Array.getElem?_eq_getElem (by omega)]
      exact congrArg some (hfns_ok k hk')
    · intro k hk j hj
      exact hcode_ok k (by omega) j hj
  termination_by builds.size - i

/-- Complete structural summary of `emitAllSlices fnNames builds 0 0 #[] #[] callTables`. -/
theorem emitAllSlices_spec (fnNames : Array String) (builds : Array FnSliceBuild)
    (callTables : Array (Array UInt32) := #[]) :
    let P' := emitAllSlices fnNames builds 0 0 #[] #[] callTables
    P'.fnNames = fnNames ∧
    P'.fns.size = builds.size ∧
    P'.code.size = builds.foldl (fun s b => s + b.pre.size) 0 ∧
    (∀ (k : Nat) (hk : k < builds.size),
      P'.fns[k]? = some {
        entry := UInt32.ofNat (prefixSliceSize builds k)
        codeLen := UInt32.ofNat builds[k].pre.size
        arity := builds[k].fn.arity
        retCount := builds[k].fn.retCount
        numSlots := builds[k].newNumSlots }) ∧
    (∀ (k : Nat) (hk : k < builds.size) (j : Nat) (hj : j < builds[k].pre.size),
      P'.code[prefixSliceSize builds k + j]? =
        some (remapInstr builds[k].pcMap builds[k].fn.entry.toNat
          (prefixSliceSize builds k) builds[k].pre[j])) ∧
    P'.callTables = callTables :=
  emitAllSlices_aux fnNames builds 0 0 #[] #[] callTables (Nat.zero_le _) rfl
    (prefixSliceSize_zero builds).symm rfl
    (fun _ hk => absurd hk (Nat.not_lt_zero _))
    (fun _ hk => absurd hk (Nat.not_lt_zero _))

/-- Generic `Prog.wf` preservation for `emitAllSlices`. -/
theorem emitAllSlices_wf {P : Prog} (hwf : P.wf = true) (builds : Array FnSliceBuild)
    (callTables : Array (Array UInt32) := #[])
    (hbsz : builds.size = P.fns.size)
    (htot : builds.foldl (fun s b => s + b.pre.size) 0 < 2 ^ 32)
    (hfn_eq : ∀ (k : Nat) (hk : k < P.fns.size), (builds[k]'(hbsz ▸ hk)).fn = P.fns[k])
    (hslice_ok : ∀ (k : Nat) (hk : k < P.fns.size),
      let b := builds[k]'(hbsz ▸ hk)
      let fn := P.fns[k]
      0 < b.pre.size ∧
      fn.arity.toNat ≤ b.newNumSlots.toNat ∧
      (∀ (j : Nat) (hj : j < b.pre.size),
        b.pre[j].wf P.fns { fn with numSlots := b.newNumSlots } = true ∧
        ∀ tgt, b.pre[j].tgt? = some tgt →
          fn.entry.toNat ≤ tgt.toNat ∧
          tgt.toNat - fn.entry.toNat < fn.codeLen.toNat ∧
          b.pcMap.getD (tgt.toNat - fn.entry.toNat) 0 < b.pre.size)) :
    (emitAllSlices P.fnNames builds 0 0 #[] #[] callTables).wf = true := by
  obtain ⟨hP_sz, _, hP_fsz, hP_nd, _⟩ := prog_wf_props hwf
  obtain ⟨hnames, hfsz', hcsz', hfget', hcget', _⟩ :=
    emitAllSlices_spec P.fnNames builds callTables
  let P' := emitAllSlices P.fnNames builds 0 0 #[] #[] callTables
  change P'.wf = true
  have hfsz_eq : P'.fns.size = P.fns.size := hfsz'.trans hbsz
  have hsig : ∀ (k : Nat) (hk : k < P.fns.size),
      (P'.fns[k]'(hfsz_eq ▸ hk)).arity = P.fns[k].arity ∧
      (P'.fns[k]'(hfsz_eq ▸ hk)).retCount = P.fns[k].retCount := by
    intro k hk
    have h1 := hfget' k (hbsz ▸ hk)
    rw [Array.getElem?_eq_getElem (hfsz_eq ▸ hk)] at h1
    have h2 := Option.some.inj h1
    rw [h2]; dsimp only; rw [hfn_eq k hk]; exact ⟨rfl, rfl⟩
  unfold Prog.wf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.all_eq_true]
  refine ⟨⟨⟨⟨by rw [hnames, hfsz_eq]; exact hP_sz, by rw [hcsz']; exact htot⟩,
    by rw [hfsz_eq]; exact hP_fsz⟩, by rw [hnames]; exact hP_nd⟩, fun idx hidx => ?_⟩
  have hidxP : idx < P.fns.size := hfsz_eq ▸ hidx
  have hidxB : idx < builds.size := hbsz ▸ hidxP
  have h1 := hfget' idx hidxB
  rw [Array.getElem?_eq_getElem hidx] at h1
  have hfn' : P'.fns[idx] =
      { entry := UInt32.ofNat (prefixSliceSize builds idx)
        codeLen := UInt32.ofNat builds[idx].pre.size
        arity := builds[idx].fn.arity
        retCount := builds[idx].fn.retCount
        numSlots := builds[idx].newNumSlots } :=
    Option.some.inj h1
  have hle_tot : prefixSliceSize builds idx + builds[idx].pre.size ≤
      builds.foldl (fun s b => s + b.pre.size) 0 := by
    rw [← prefixSliceSize_succ hidxB, ← prefixSliceSize_all builds]
    exact prefixSliceSize_mono (by omega) (Nat.le_refl _)
  have hpref_lt : prefixSliceSize builds idx < 2 ^ 32 := by omega
  have hpre_lt : builds[idx].pre.size < 2 ^ 32 := by omega
  have hent_eq : P'.fns[idx].entry.toNat = prefixSliceSize builds idx := by
    rw [hfn']; dsimp only; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hpref_lt]
  have hlen_eq : P'.fns[idx].codeLen.toNat = builds[idx].pre.size := by
    rw [hfn']; dsimp only; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hpre_lt]
  have hns_eq : P'.fns[idx].numSlots = builds[idx].newNumSlots := by rw [hfn']
  have hrc_eq : P'.fns[idx].retCount = P.fns[idx].retCount := (hsig idx hidxP).2
  have har_eq : P'.fns[idx].arity = P.fns[idx].arity := (hsig idx hidxP).1
  obtain ⟨hpos, har_le, hpre_wf⟩ := hslice_ok idx hidxP
  refine ⟨⟨⟨by rw [hlen_eq]; exact hpos, by rw [hent_eq, hlen_eq, hcsz']; exact hle_tot⟩,
    by rw [har_eq, hns_eq]; exact har_le⟩, ?_⟩
  rw [wfRange_iff, hent_eq, hlen_eq]
  intro j hj
  obtain ⟨hjwf, hjtgt⟩ := hpre_wf j hj
  refine ⟨remapInstr builds[idx].pcMap builds[idx].fn.entry.toNat
      (prefixSliceSize builds idx) builds[idx].pre[j], hcget' idx hidxB j hj, ?_⟩
  rw [hfn_eq idx hidxP]
  exact remapInstr_wf (caller := { P.fns[idx] with numSlots := builds[idx].newNumSlots })
    hfsz_eq hsig hns_eq hrc_eq hent_eq hlen_eq (by omega) hjwf hjtgt

/-- Generic `Prog.closed` preservation for `emitAllSlices`. -/
theorem emitAllSlices_closed (fnNames : Array String) (builds : Array FnSliceBuild)
    (callTables : Array (Array UInt32) := #[])
    (htot : builds.foldl (fun s b => s + b.pre.size) 0 < 2 ^ 32)
    (hpos : ∀ (k : Nat) (hk : k < builds.size), 0 < builds[k].pre.size)
    (hterm : ∀ (k : Nat) (hk : k < builds.size),
      (builds[k].pre.getD (builds[k].pre.size - 1) .trap).isTerminator = true) :
    (emitAllSlices fnNames builds 0 0 #[] #[] callTables).closed = true := by
  obtain ⟨_, hfsz', _, hfget', hcget', _⟩ := emitAllSlices_spec fnNames builds callTables
  let P' := emitAllSlices fnNames builds 0 0 #[] #[] callTables
  change P'.closed = true
  unfold Prog.closed
  rw [Array.all_eq_true]
  intro idx hidx
  have hidxB : idx < builds.size := hfsz' ▸ hidx
  have h1 := hfget' idx hidxB
  rw [Array.getElem?_eq_getElem hidx] at h1
  have hfn' : P'.fns[idx] =
      { entry := UInt32.ofNat (prefixSliceSize builds idx)
        codeLen := UInt32.ofNat builds[idx].pre.size
        arity := builds[idx].fn.arity
        retCount := builds[idx].fn.retCount
        numSlots := builds[idx].newNumSlots } :=
    Option.some.inj h1
  have hle_tot : prefixSliceSize builds idx + builds[idx].pre.size ≤
      builds.foldl (fun s b => s + b.pre.size) 0 := by
    rw [← prefixSliceSize_succ hidxB, ← prefixSliceSize_all builds]
    exact prefixSliceSize_mono (by omega) (Nat.le_refl _)
  have hbp := hpos idx hidxB
  have hent_eq : P'.fns[idx].entry.toNat = prefixSliceSize builds idx := by
    rw [hfn']; dsimp only; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hlen_eq : P'.fns[idx].codeLen.toNat = builds[idx].pre.size := by
    rw [hfn']; dsimp only; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold FnInfo.closed
  rw [hent_eq, hlen_eq, show prefixSliceSize builds idx + builds[idx].pre.size - 1 =
      prefixSliceSize builds idx + (builds[idx].pre.size - 1) by omega,
    hcget' idx hidxB (builds[idx].pre.size - 1) (by omega)]
  dsimp only
  rw [remapInstr_isTerminator]
  have hlast := hterm idx hidxB
  have hlt_last : builds[idx].pre.size - 1 < builds[idx].pre.size := by omega
  simpa [Array.getD, hlt_last] using hlast

/-! ## 2b. Contiguous Function Layout & `SameStackMeta` (`RB64.Prog.evalSp` Preservation) -/

private theorem checkFnContigLoop_ge_rb64 (fns : Array FnInfo) (idx curEntry j : Nat)
    (hloop : checkFnContigLoop fns idx curEntry = true)
    (hle : idx ≤ j) (hj : j < fns.size) :
    curEntry ≤ fns[j].entry.toNat ∧ 0 < fns[j].codeLen.toNat := by
  have hidx : idx < fns.size := Nat.lt_of_le_of_lt hle hj
  unfold checkFnContigLoop at hloop
  simp only [hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hloop
  rcases hloop with ⟨⟨hlen, hentry⟩, hrec⟩
  by_cases heq : j = idx
  · subst heq; exact ⟨by omega, hlen⟩
  · have ⟨hle', hlen'⟩ :=
      checkFnContigLoop_ge_rb64 fns (idx + 1) (curEntry + fns[idx].codeLen.toNat) j hrec
        (by omega) hj
    exact ⟨by omega, hlen'⟩
termination_by fns.size - idx

private theorem pcStackBytesLoop_eq_of_contig_rb64 (fns : Array FnInfo)
    (fnStackBytes : Array UInt32) (pc idx curEntry j : Nat)
    (hloop : checkFnContigLoop fns idx curEntry = true)
    (hle : idx ≤ j) (hj : j < fns.size)
    (hge : fns[j].entry.toNat ≤ pc) (hlt : pc < fns[j].entry.toNat + fns[j].codeLen.toNat) :
    pcStackBytesLoop fns fnStackBytes pc idx = fnStackBytes.getD j 0 := by
  have hidx : idx < fns.size := Nat.lt_of_le_of_lt hle hj
  have hloop' := hloop
  unfold checkFnContigLoop at hloop'
  simp only [hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hloop'
  rcases hloop' with ⟨⟨_, hentry⟩, hrec⟩
  unfold pcStackBytesLoop
  simp only [hidx, ↓reduceDIte]
  by_cases heq : j = idx
  · subst heq
    have hcond : (decide (fns[j].entry.toNat ≤ pc) &&
        decide (pc < fns[j].entry.toNat + fns[j].codeLen.toNat)) = true := by
      simp [hge, hlt]
    simp [hcond]
  · have ⟨hle', _⟩ :=
      checkFnContigLoop_ge_rb64 fns (idx + 1) (curEntry + fns[idx].codeLen.toNat) j hrec
        (by omega) hj
    have hnot : ¬(pc < fns[idx].entry.toNat + fns[idx].codeLen.toNat) := by omega
    have hcond : (decide (fns[idx].entry.toNat ≤ pc) &&
        decide (pc < fns[idx].entry.toNat + fns[idx].codeLen.toNat)) = false := by
      simp [hnot]
    simp only [hcond]
    exact pcStackBytesLoop_eq_of_contig_rb64 fns fnStackBytes pc (idx + 1)
      (curEntry + fns[idx].codeLen.toNat) j hrec (by omega) hj hge hlt
termination_by fns.size - idx

theorem pcStackBytes_eq_of_stackLayoutOk_rb64 {fns : Array FnInfo}
    {fnStackBytes : Array UInt32} {j pc : Nat}
    (hok : stackLayoutOk fns fnStackBytes = true) (hj : j < fns.size)
    (hge : fns[j].entry.toNat ≤ pc) (hlt : pc < fns[j].entry.toNat + fns[j].codeLen.toNat) :
    pcStackBytes fns fnStackBytes pc = fnStackBytes.getD j 0 := by
  unfold stackLayoutOk at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨hne, _⟩, hcontig⟩
  unfold pcStackBytes
  rw [hne]
  exact pcStackBytesLoop_eq_of_contig_rb64 fns fnStackBytes pc 0 0 j hcontig
    (Nat.zero_le _) hj hge hlt

private theorem checkFnContigLoop_of_prefix_rb64 (fns : Array FnInfo) (prefixFn : Nat → Nat)
    (hstep : ∀ i (hi : i < fns.size),
      0 < fns[i].codeLen.toNat ∧
      fns[i].entry.toNat = prefixFn i ∧
      prefixFn (i + 1) = prefixFn i + fns[i].codeLen.toNat)
    (idx : Nat) :
    checkFnContigLoop fns idx (prefixFn idx) = true := by
  unfold checkFnContigLoop
  by_cases h : idx < fns.size
  · obtain ⟨hpos, hent, hnxt⟩ := hstep idx h
    simp only [h, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hpos, hent⟩, hnxt ▸ checkFnContigLoop_of_prefix_rb64 fns prefixFn hstep (idx + 1)⟩
  · simp [h]
termination_by fns.size - idx

theorem checkFnContig_of_prefix_rb64 (fns : Array FnInfo) (prefixFn : Nat → Nat)
    (h0 : prefixFn 0 = 0)
    (hstep : ∀ i (hi : i < fns.size),
      0 < fns[i].codeLen.toNat ∧
      fns[i].entry.toNat = prefixFn i ∧
      prefixFn (i + 1) = prefixFn i + fns[i].codeLen.toNat) :
    checkFnContig fns = true := by
  unfold checkFnContig
  simpa [h0] using checkFnContigLoop_of_prefix_rb64 fns prefixFn hstep 0

/-- `emitAllSlices` produces contiguous non-empty function code ranges (`checkFnContig = true`). -/
theorem emitAllSlices_checkFnContig (fnNames : Array String) (builds : Array FnSliceBuild)
    (callTables : Array (Array UInt32) := #[])
    (htot : builds.foldl (fun s b => s + b.pre.size) 0 < 2 ^ 32)
    (hpos : ∀ (k : Nat) (hk : k < builds.size), 0 < builds[k].pre.size) :
    checkFnContig (emitAllSlices fnNames builds 0 0 #[] #[] callTables).fns = true := by
  obtain ⟨_, hfsz', _, hfget', _, _⟩ := emitAllSlices_spec fnNames builds callTables
  let P' := emitAllSlices fnNames builds 0 0 #[] #[] callTables
  refine checkFnContig_of_prefix_rb64 P'.fns (prefixSliceSize builds)
    (prefixSliceSize_zero builds) fun i hi => ?_
  have hiB : i < builds.size := hfsz' ▸ hi
  have h1 := hfget' i hiB
  rw [Array.getElem?_eq_getElem hi] at h1
  have hfn' := Option.some.inj h1
  have hle_tot : prefixSliceSize builds i + builds[i].pre.size ≤
      builds.foldl (fun s b => s + b.pre.size) 0 := by
    rw [← prefixSliceSize_succ hiB, ← prefixSliceSize_all builds]
    exact prefixSliceSize_mono (by omega) (Nat.le_refl _)
  have hent_eq : P'.fns[i].entry.toNat = prefixSliceSize builds i := by
    rw [hfn']; dsimp only; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hlen_eq : P'.fns[i].codeLen.toNat = builds[i].pre.size := by
    rw [hfn']; dsimp only; rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ⟨hlen_eq ▸ hpos i hiB, hent_eq, by rw [hlen_eq, prefixSliceSize_succ hiB]⟩

/-- Agreement of active stack-slab metadata between two `RB64.Prog`s across an optimizer pass. -/
@[expose] def SameStackMeta (P P' : Prog) : Prop :=
  (P.stackActive = false ∧ P'.stackActive = false) ∨
  (P.stackActive = true ∧ P'.stackActive = true ∧
    P'.fnStackBytes = P.fnStackBytes ∧ P'.spInit = P.spInit)

/-- Pair of PCs located inside the same function index `idx` of `P` and `P'`. -/
@[expose] def PcPairRel (P P' : Prog) (pc pc' : Nat) : Prop :=
  ∃ idx : Nat, ∃ h1 : idx < P.fns.size, ∃ h2 : idx < P'.fns.size,
    P.fns[idx].entry.toNat ≤ pc ∧ pc < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ∧
    P'.fns[idx].entry.toNat ≤ pc' ∧ pc' < P'.fns[idx].entry.toNat + P'.fns[idx].codeLen.toNat

/-- Pointwise `PcPairRel` over caller return-PC lists. -/
inductive PcListRel (P P' : Prog) : List Nat → List Nat → Prop where
  | nil : PcListRel P P' [] []
  | cons {x y : Nat} {xs ys : List Nat} :
      PcPairRel P P' x y → PcListRel P P' xs ys → PcListRel P P' (x :: xs) (y :: ys)

theorem sameStackMeta_refl (P : Prog) : SameStackMeta P P := by
  cases h : P.stackActive
  · exact Or.inl ⟨h, h⟩
  · exact Or.inr ⟨h, h, rfl, rfl⟩

theorem sameStackMeta_trans {P Q R : Prog} (h1 : SameStackMeta P Q) (h2 : SameStackMeta Q R) :
    SameStackMeta P R := by
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb, hfsb1, hsp1⟩
  · rcases h2 with ⟨_, hc⟩ | ⟨hb', _, _, _⟩
    · exact Or.inl ⟨ha, hc⟩
    · rw [hb] at hb'; cases hb'
  · rcases h2 with ⟨hb', _⟩ | ⟨_, hc, hfsb2, hsp2⟩
    · rw [hb] at hb'; cases hb'
    · exact Or.inr ⟨ha, hc, hfsb2.trans hfsb1, hsp2.trans hsp1⟩

theorem sameStackMeta_of_gated {P P' : Prog}
    (hsz : P'.fns.size = P.fns.size)
    (hc2 : checkFnContig P'.fns = true)
    (hfsb : P'.fnStackBytes = if P.stackActive then P.fnStackBytes else #[])
    (hsp : P'.spInit = if P.stackActive then P.spInit else 0) :
    SameStackMeta P P' := by
  cases h : P.stackActive
  · refine Or.inl ⟨h, ?_⟩
    have hfsb0 : P'.fnStackBytes = #[] := by rw [hfsb]; simp [h]
    simp [Prog.stackActive, stackLayoutOk, hfsb0]
  · have hfsb1 : P'.fnStackBytes = P.fnStackBytes := by rw [hfsb]; simp [h]
    have hsp1 : P'.spInit = P.spInit := by rw [hsp]; simp [h]
    refine Or.inr ⟨h, ?_, hfsb1, hsp1⟩
    have hok : stackLayoutOk P.fns P.fnStackBytes = true := h
    unfold stackLayoutOk at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    unfold Prog.stackActive stackLayoutOk
    simp [hfsb1, hsz, hc2, hok.1.1, hok.1.2]

theorem SameStackMeta.evalSp_eq {P P' : Prog} (hsm : SameStackMeta P P')
    {pc pc' : Nat} {stkPcs stkPcs' : List Nat}
    (hpc : PcPairRel P P' pc pc')
    (hstk : PcListRel P P' stkPcs stkPcs') :
    P'.evalSp pc' stkPcs' = P.evalSp pc stkPcs := by
  rcases hsm with ⟨ha, ha'⟩ | ⟨ha, ha', hfsb, hsp⟩
  · unfold Prog.evalSp evalSpAt
    have h1 : stackLayoutOk P.fns P.fnStackBytes = false := ha
    have h2 : stackLayoutOk P'.fns P'.fnStackBytes = false := ha'
    simp [h1, h2]
  · have hok : stackLayoutOk P.fns P.fnStackBytes = true := ha
    have hok' : stackLayoutOk P'.fns P'.fnStackBytes = true := ha'
    have hpc_eq : ∀ {q q'}, PcPairRel P P' q q' →
        pcStackBytes P'.fns P'.fnStackBytes q' = pcStackBytes P.fns P.fnStackBytes q := by
      rintro q q' ⟨idx, h1, h2, hge1, hlt1, hge2, hlt2⟩
      rw [pcStackBytes_eq_of_stackLayoutOk_rb64 hok h1 hge1 hlt1,
        pcStackBytes_eq_of_stackLayoutOk_rb64 hok' h2 hge2 hlt2, hfsb]
    have hsum_eq : ∀ {xs ys}, PcListRel P P' xs ys →
        sumStackBytes P'.fns P'.fnStackBytes ys = sumStackBytes P.fns P.fnStackBytes xs := by
      intro xs ys hfor
      induction hfor with
      | nil => rfl
      | cons hr _ ih => simp only [sumStackBytes, hpc_eq hr, ih]
    unfold Prog.evalSp evalSpAt
    simp only [hok, hok', ↓reduceIte, hsp, hpc_eq hpc, hsum_eq hstk]

theorem Prog.evalSp_eq_within_fn (P : Prog) {idx : Nat} (hidx : idx < P.fns.size)
    {pc1 pc2 : Nat} (stkPcs : List Nat)
    (hge1 : P.fns[idx].entry.toNat ≤ pc1)
    (hlt1 : pc1 < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat)
    (hge2 : P.fns[idx].entry.toNat ≤ pc2)
    (hlt2 : pc2 < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat) :
    P.evalSp pc1 stkPcs = P.evalSp pc2 stkPcs := by
  unfold Prog.evalSp evalSpAt
  cases hok : stackLayoutOk P.fns P.fnStackBytes with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [pcStackBytes_eq_of_stackLayoutOk_rb64 hok hidx hge1 hlt1,
      pcStackBytes_eq_of_stackLayoutOk_rb64 hok hidx hge2 hlt2]

/-! ## 3. Multi-Step Runner (`runSteps`) & Whole-Program Simulation Combinator (`ProgSimSpec`) -/

/-- Execute `k` consecutive `RB64.step` transitions in `P`,
returning `some s'` on a `.next` chain. -/
@[expose] public def runSteps (P : Prog) : Nat → AVM.State → Option AVM.State
  | 0, s => some s
  | k + 1, s =>
    match step P s with
    | .next s₁ => runSteps P k s₁
    | _ => none

theorem runSteps_zero (P : Prog) (s : AVM.State) : runSteps P 0 s = some s := rfl

theorem runSteps_one {P : Prog} {s s₁ : AVM.State} (h : step P s = .next s₁) :
    runSteps P 1 s = some s₁ := by
  simp [runSteps, h]

theorem runSteps_add {P : Prog} :
    ∀ {k1 k2 : Nat} {s s1 s2 : AVM.State},
      runSteps P k1 s = some s1 → runSteps P k2 s1 = some s2 →
      runSteps P (k1 + k2) s = some s2
  | 0, _, _, _, _, h1, h2 => by
    simp [runSteps] at h1; subst h1; simpa [Nat.zero_add] using h2
  | k1 + 1, k2, s, s1, s2, h1, h2 => by
    simp only [runSteps] at h1
    cases hst : step P s with
    | next s' =>
      rw [hst] at h1
      rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega, runSteps, hst]
      exact runSteps_add h1 h2
    | done _ _ => rw [hst] at h1; cases h1
    | trap => rw [hst] at h1; cases h1

theorem runSteps_run_done {P : Prog} :
    ∀ {k n : Nat} {s s' : AVM.State} {res : List UInt64} {m : Mem 64},
      runSteps P k s = some s' → run P n s' = .done res m →
      run P (k + n) s = .done res m
  | 0, _, _, _, _, _, h1, h2 => by
    simp [runSteps] at h1; subst h1; simpa [Nat.zero_add] using h2
  | k + 1, n, s, s', res, m, h1, h2 => by
    simp only [runSteps] at h1
    cases hst : step P s with
    | next s1 =>
      rw [hst] at h1
      rw [show k + 1 + n = (k + n) + 1 by omega, run, hst]
      exact runSteps_run_done h1 h2
    | done _ _ => rw [hst] at h1; cases h1
    | trap => rw [hst] at h1; cases h1

theorem run_eq_of_runSteps {P : Prog} :
    ∀ {k fuel : Nat} {s s' : AVM.State},
      runSteps P k s = some s' → k ≤ fuel →
      run P fuel s = run P (fuel - k) s'
  | 0, _, _, _, h1, _ => by
    simp [runSteps] at h1; subst h1; rfl
  | k + 1, 0, _, _, _, hle => by omega
  | k + 1, fuel + 1, s, s', h1, hle => by
    simp only [runSteps] at h1
    cases hst : step P s with
    | next s1 =>
      rw [hst] at h1
      simp only [run, hst, Nat.succ_sub_succ_eq_sub]
      exact run_eq_of_runSteps h1 (by omega)
    | done _ _ => rw [hst] at h1; cases h1
    | trap => rw [hst] at h1; cases h1

/-- Local simulation progress witness returned by `ProgSimSpec.step_sim` from one related
configuration `(s, s')` at function `idx`, local offsets `(k, j)`. Covers:
* `done`: immediate target completion (e.g., direct `.done` match).
* `localStep`: `srcSteps ≥ 1` source steps matched by `dstSteps ≥ 0` target steps in the same
  function (covers `0`-step stutter for skipped copies/fallthrough `jmp`, `1`-to-`1` steps,
  `1`-to-`(m+1)` `movI` prefix + body, and `m`-to-`n` basic-block fusion!).
* `callStep`: `srcSteps ≥ 1` source steps entering `calleeIdx` matched by `dstSteps ≥ 1` target
  steps pushing a `SavedInv`-related return continuation and entering `calleeIdx` at `(0, 0)`.
* `retStep`: `srcPref` source steps and `dstPref` target steps reaching matching `.core (.bret ..)`
  instructions with equal return slices (`ProgPassSim` handles empty-stack `.done` and non-empty
  caller-stack pop + `ret_restore` automatically). -/
inductive StepResult {P P' : Prog}
    (fns_size : P'.fns.size = P.fns.size)
    (LocalInv : (idx : Nat) → idx < P.fns.size → Nat → Nat → List UInt64 → List UInt64 → Prop)
    (SavedInv : (idx : Nat) → idx < P.fns.size → Nat → Nat → Nat → Slot → Slot →
      List UInt64 → List UInt64 → Prop)
    (idx : Nat) (hidx : idx < P.fns.size)
    (s s' : AVM.State) (fuel : Nat) (res : List UInt64) (m' : Mem 64) : Prop where
  | done (dstSteps : Nat) (h : run P' dstSteps s' = .done res m')
  | localStep (srcSteps dstSteps : Nat) (hsrc : 0 < srcSteps) (hle : srcSteps ≤ fuel)
      (s₁ s₁' : AVM.State)
      (h1 : runSteps P srcSteps s = some s₁)
      (h2 : runSteps P' dstSteps s' = some s₁')
      (hstk : s₁.stk = s.stk) (hstk' : s₁'.stk = s'.stk)
      (hmem : s₁.mem = s₁'.mem)
      (hrc : s₁.retCount = P.fns[idx].retCount.toNat)
      (hrc' : s₁'.retCount = P.fns[idx].retCount.toNat)
      (k₁ j₁ : Nat)
      (hk₁ : k₁ < P.fns[idx].codeLen.toNat)
      (hj₁ : j₁ < (P'.fns[idx]'(fns_size ▸ hidx)).codeLen.toNat)
      (hpc : s₁.pc = P.fns[idx].entry.toNat + k₁)
      (hpc' : s₁'.pc = (P'.fns[idx]'(fns_size ▸ hidx)).entry.toNat + j₁)
      (hinv : LocalInv idx hidx k₁ j₁ s₁.frame s₁'.frame)
  | callStep (srcSteps dstSteps : Nat) (hsrc : 0 < srcSteps) (hle : srcSteps ≤ fuel)
      (calleeIdx : Nat) (hcal : calleeIdx < P.fns.size)
      (s₁ s₁' : AVM.State)
      (h1 : runSteps P srcSteps s = some s₁)
      (h2 : runSteps P' dstSteps s' = some s₁')
      (sf sf' : AVM.SavedFrame) (k₁ j₁ : Nat)
      (hk₁ : k₁ < P.fns[idx].codeLen.toNat)
      (hj₁ : j₁ < (P'.fns[idx]'(fns_size ▸ hidx)).codeLen.toNat)
      (hstk : s₁.stk = sf :: s.stk) (hstk' : s₁'.stk = sf' :: s'.stk)
      (hsf_pc : sf.pc = P.fns[idx].entry.toNat + k₁)
      (hsf'_pc : sf'.pc = (P'.fns[idx]'(fns_size ▸ hidx)).entry.toNat + j₁)
      (hsf_rc : sf.retCount = P.fns[idx].retCount.toNat)
      (hsf'_rc : sf'.retCount = P.fns[idx].retCount.toNat)
      (hsaved : SavedInv idx hidx P.fns[calleeIdx].retCount.toNat k₁ j₁
        sf.retBase sf'.retBase sf.frame sf'.frame)
      (hmem : s₁.mem = s₁'.mem)
      (hcal_pc : s₁.pc = P.fns[calleeIdx].entry.toNat)
      (hcal'_pc : s₁'.pc = (P'.fns[calleeIdx]'(fns_size ▸ hcal)).entry.toNat)
      (hcal_rc : s₁.retCount = P.fns[calleeIdx].retCount.toNat)
      (hcal'_rc : s₁'.retCount = P.fns[calleeIdx].retCount.toNat)
      (hcal_inv : LocalInv calleeIdx hcal 0 0 s₁.frame s₁'.frame)
  | retStep (srcPref dstPref : Nat) (hle : srcPref < fuel)
      (sA s'A : AVM.State) (resBase resB : Slot)
      (h1 : runSteps P srcPref s = some sA)
      (h2 : runSteps P' dstPref s' = some s'A)
      (hstk : sA.stk = s.stk) (hstk' : s'A.stk = s'.stk)
      (hmem : sA.mem = s'A.mem)
      (hrc : sA.retCount = P.fns[idx].retCount.toNat)
      (hrc' : s'A.retCount = P.fns[idx].retCount.toNat)
      (hcode : P.code[sA.pc]? = some (.core (.bret resBase)))
      (hcode' : P'.code[s'A.pc]? = some (.core (.bret resB)))
      (hres : AVM.readSlice sA.frame resBase.toNat sA.retCount =
        AVM.readSlice s'A.frame resB.toNat s'A.retCount)

/-- Reusable whole-program forward simulation contract lifting per-function / per-block
simulation across `RB64.run`'s call/return stack (`SlotAlloc`, `CopyProp`, and `checkBlockOpt`). -/
structure ProgSimSpec (P P' : Prog) : Type 1 where
  LocalInv : (idx : Nat) → idx < P.fns.size → Nat → Nat → List UInt64 → List UInt64 → Prop
  SavedInv : (idx : Nat) → idx < P.fns.size → Nat → Nat → Nat → Slot → Slot →
    List UInt64 → List UInt64 → Prop
  fns_size : P'.fns.size = P.fns.size
  fnNames_eq : P'.fnNames = P.fnNames
  stackMeta : SameStackMeta P P'
  codeLen_pos : ∀ (idx : Nat) (h : idx < P.fns.size),
    0 < P.fns[idx].codeLen.toNat ∧ 0 < (P'.fns[idx]'(fns_size ▸ h)).codeLen.toNat
  fn_sig : ∀ (idx : Nat) (h : idx < P.fns.size),
    (P'.fns[idx]'(fns_size ▸ h)).arity = P.fns[idx].arity ∧
    (P'.fns[idx]'(fns_size ▸ h)).retCount = P.fns[idx].retCount
  init_ok : ∀ (idx : Nat) (h : idx < P.fns.size) (args : List UInt64),
    LocalInv idx h 0 0
      (AVM.initFrame P.fns[idx].numSlots.toNat args)
      (AVM.initFrame (P'.fns[idx]'(fns_size ▸ h)).numSlots.toNat args)
  ret_restore : ∀ (idx : Nat) (h : idx < P.fns.size) (curRet k j : Nat)
    (rb rb' : Slot) (f f' res : List UInt64),
    res.length = curRet →
    SavedInv idx h curRet k j rb rb' f f' →
    LocalInv idx h k j (AVM.writeSlice f rb.toNat res) (AVM.writeSlice f' rb'.toNat res)
  step_sim : ∀ (idx : Nat) (hidx : idx < P.fns.size) (k j : Nat)
    (s s' : AVM.State) (fuel : Nat) (res : List UInt64) (m' : Mem 64),
    k < P.fns[idx].codeLen.toNat →
    j < (P'.fns[idx]'(fns_size ▸ hidx)).codeLen.toNat →
    s.pc = P.fns[idx].entry.toNat + k →
    s'.pc = (P'.fns[idx]'(fns_size ▸ hidx)).entry.toNat + j →
    s.retCount = P.fns[idx].retCount.toNat →
    s'.retCount = P.fns[idx].retCount.toNat →
    s.mem = s'.mem →
    (∀ pc₁ pc₂,
      P.fns[idx].entry.toNat ≤ pc₁ → pc₁ < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat →
      (P'.fns[idx]'(fns_size ▸ hidx)).entry.toNat ≤ pc₂ →
      pc₂ < (P'.fns[idx]'(fns_size ▸ hidx)).entry.toNat +
        (P'.fns[idx]'(fns_size ▸ hidx)).codeLen.toNat →
      P'.evalSp pc₂ (s'.stk.map (·.pc)) = P.evalSp pc₁ (s.stk.map (·.pc))) →
    LocalInv idx hidx k j s.frame s'.frame →
    run P fuel s = .done res m' →
    StepResult fns_size LocalInv SavedInv idx hidx s s' fuel res m'

/-- Call-stack simulation invariant derived automatically from `ProgSimSpec`. -/
inductive StackRel {P P' : Prog} (spec : ProgSimSpec P P') :
    Nat → List AVM.SavedFrame → List AVM.SavedFrame → Prop where
  | nil {curRet : Nat} : StackRel spec curRet [] []
  | cons {curRet idx : Nat} (hidx : idx < P.fns.size) {k j : Nat}
      (hk : k < P.fns[idx].codeLen.toNat)
      (hj : j < (P'.fns[idx]'(spec.fns_size ▸ hidx)).codeLen.toNat)
      {sf sf' : AVM.SavedFrame} {rest rest' : List AVM.SavedFrame}
      (hpc : sf.pc = P.fns[idx].entry.toNat + k)
      (hpc' : sf'.pc = (P'.fns[idx]'(spec.fns_size ▸ hidx)).entry.toNat + j)
      (hrc : sf.retCount = P.fns[idx].retCount.toNat)
      (hrc' : sf'.retCount = P.fns[idx].retCount.toNat)
      (hsaved : spec.SavedInv idx hidx curRet k j sf.retBase sf'.retBase sf.frame sf'.frame)
      (hrest : StackRel spec P.fns[idx].retCount.toNat rest rest') :
      StackRel spec curRet (sf :: rest) (sf' :: rest')

theorem StackRel.pcListRel {P P' : Prog} {spec : ProgSimSpec P P'} {curRet : Nat}
    {stk stk' : List AVM.SavedFrame} (h : StackRel spec curRet stk stk') :
    PcListRel P P' (stk.map (·.pc)) (stk'.map (·.pc)) := by
  induction h with
  | nil => exact PcListRel.nil
  | cons hidx hk hj hpc hpc' _ _ _ _ ih =>
    simp only [List.map_cons]
    exact PcListRel.cons ⟨_, hidx, spec.fns_size ▸ hidx, by omega, by omega, by omega, by omega⟩ ih

/-- Whole-state simulation invariant derived automatically from `ProgSimSpec`. -/
@[expose] public def StateRel {P P' : Prog} (spec : ProgSimSpec P P') (s s' : AVM.State) : Prop :=
  ∃ (idx : Nat) (hidx : idx < P.fns.size) (k j : Nat),
    k < P.fns[idx].codeLen.toNat ∧
    j < (P'.fns[idx]'(spec.fns_size ▸ hidx)).codeLen.toNat ∧
    s.pc = P.fns[idx].entry.toNat + k ∧
    s'.pc = (P'.fns[idx]'(spec.fns_size ▸ hidx)).entry.toNat + j ∧
    s.retCount = P.fns[idx].retCount.toNat ∧
    s'.retCount = P.fns[idx].retCount.toNat ∧
    s.mem = s'.mem ∧
    spec.LocalInv idx hidx k j s.frame s'.frame ∧
    StackRel spec P.fns[idx].retCount.toNat s.stk s'.stk

/-- Core whole-program forward simulation lifted by strong induction on source fuel. -/
theorem ProgSimSpec.sim_run {P P' : Prog} (spec : ProgSimSpec P P') :
    ∀ (fuel : Nat) (s s' : AVM.State) (res : List UInt64) (m' : Mem 64),
      StateRel spec s s' →
      run P fuel s = .done res m' →
      ∃ steps, run P' steps s' = .done res m' := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih s s' res m' hrel hrun
  rcases hrel with ⟨idx, hidx, k, j, hk, hj, hpc, hpc', hrc, hrc', hmem, hinv, hstk⟩
  have hsp : ∀ pc₁ pc₂,
      P.fns[idx].entry.toNat ≤ pc₁ → pc₁ < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat →
      (P'.fns[idx]'(spec.fns_size ▸ hidx)).entry.toNat ≤ pc₂ →
      pc₂ < (P'.fns[idx]'(spec.fns_size ▸ hidx)).entry.toNat +
        (P'.fns[idx]'(spec.fns_size ▸ hidx)).codeLen.toNat →
      P'.evalSp pc₂ (s'.stk.map (·.pc)) = P.evalSp pc₁ (s.stk.map (·.pc)) :=
    fun pc₁ pc₂ hge1 hlt1 hge2 hlt2 =>
      spec.stackMeta.evalSp_eq ⟨idx, hidx, spec.fns_size ▸ hidx, hge1, hlt1, hge2, hlt2⟩
        hstk.pcListRel
  have hstep := spec.step_sim idx hidx k j s s' fuel res m' hk hj hpc hpc' hrc hrc' hmem hsp
    hinv hrun
  cases hstep with
  | done dstSteps hdone =>
    exact ⟨dstSteps, hdone⟩
  | localStep srcSteps dstSteps hsrc hle s₁ s₁' h1 h2 hs1 hs1' hm1 hrc1 hrc1'
      k₁ j₁ hk₁ hj₁ hpc1 hpc1' hinv1 =>
    have hrun1 : run P (fuel - srcSteps) s₁ = .done res m' := by
      rw [← run_eq_of_runSteps h1 hle]; exact hrun
    have hrel1 : StateRel spec s₁ s₁' :=
      ⟨idx, hidx, k₁, j₁, hk₁, hj₁, hpc1, hpc1', hrc1, hrc1', hm1, hinv1,
        by rw [hs1, hs1']; exact hstk⟩
    obtain ⟨steps', hdone'⟩ := ih (fuel - srcSteps) (by omega) s₁ s₁' res m' hrel1 hrun1
    exact ⟨dstSteps + steps', runSteps_run_done h2 hdone'⟩
  | callStep srcSteps dstSteps hsrc hle calleeIdx hcal s₁ s₁' h1 h2 sf sf' k₁ j₁ hk₁ hj₁
      hs1 hs1' hsf_pc hsf'_pc hsf_rc hsf'_rc hsaved hm1 hcal_pc hcal'_pc
      hcal_rc hcal'_rc hcal_inv =>
    have hrun1 : run P (fuel - srcSteps) s₁ = .done res m' := by
      rw [← run_eq_of_runSteps h1 hle]; exact hrun
    have hstk1 : StackRel spec P.fns[calleeIdx].retCount.toNat s₁.stk s₁'.stk := by
      rw [hs1, hs1']
      exact StackRel.cons hidx hk₁ hj₁ hsf_pc hsf'_pc hsf_rc hsf'_rc hsaved hstk
    have hposCal := spec.codeLen_pos calleeIdx hcal
    have hrel1 : StateRel spec s₁ s₁' :=
      ⟨calleeIdx, hcal, 0, 0, hposCal.1, hposCal.2, by simpa using hcal_pc,
        by simpa using hcal'_pc, hcal_rc, hcal'_rc, hm1, hcal_inv, hstk1⟩
    obtain ⟨steps', hdone'⟩ := ih (fuel - srcSteps) (by omega) s₁ s₁' res m' hrel1 hrun1
    exact ⟨dstSteps + steps', runSteps_run_done h2 hdone'⟩
  | retStep srcPref dstPref hle sA s'A resBase resB h1 h2 hsA hs'A hmA hrcA hrc'A
      hcode hcode' hres =>
    have hrunA : run P (fuel - srcPref) sA = .done res m' := by
      rw [← run_eq_of_runSteps h1 (Nat.le_of_lt hle)]; exact hrun
    have hsub : fuel - srcPref = (fuel - srcPref - 1) + 1 := by omega
    rw [hsub, run] at hrunA
    have hstA : step P sA = execCore P.fns (.bret resBase) sA P.callTables
        (P.evalSp sA.pc (sA.stk.map (·.pc))) P.roBase := by
      dsimp only [step]; rw [hcode]; rfl
    have hst'A : step P' s'A = execCore P'.fns (.bret resB) s'A P'.callTables
        (P'.evalSp s'A.pc (s'A.stk.map (·.pc))) P'.roBase := by
      dsimp only [step]; rw [hcode']; rfl
    rw [hstA] at hrunA
    have hstkA : StackRel spec P.fns[idx].retCount.toNat sA.stk s'A.stk := by
      rw [hsA, hs'A]; exact hstk
    generalize hstkEq1 : sA.stk = stk1 at hstkA
    generalize hstkEq2 : s'A.stk = stk2 at hstkA
    cases hstkA with
    | nil =>
      dsimp only [execCore] at hrunA
      rw [hstkEq1] at hrunA
      cases hrunA
      refine ⟨dstPref + 1, runSteps_run_done h2 ?_⟩
      dsimp only [run]
      rw [hst'A]
      dsimp only [execCore]
      rw [hstkEq2, ← hres, hmA]
    | cons hcIdx hck hcj hsf_pc hsf'_pc hsf_rc hsf'_rc hsaved hrest =>
      rename_i cIdx ck cj sf sf' rest rest'
      dsimp only [execCore] at hrunA
      rw [hstkEq1] at hrunA
      let rv := AVM.readSlice sA.frame resBase.toNat sA.retCount
      have hrv_len : rv.length = P.fns[idx].retCount.toNat := by
        rw [readSlice_length, hrcA]
      have hrel1 : StateRel spec
          { pc := sf.pc, frame := AVM.writeSlice sf.frame sf.retBase.toNat rv,
            retCount := sf.retCount, mem := sA.mem, stk := rest }
          { pc := sf'.pc, frame := AVM.writeSlice sf'.frame sf'.retBase.toNat rv,
            retCount := sf'.retCount, mem := s'A.mem, stk := rest' } :=
        ⟨cIdx, hcIdx, ck, cj, hck, hcj, hsf_pc, hsf'_pc, hsf_rc, hsf'_rc, hmA,
          spec.ret_restore cIdx hcIdx P.fns[idx].retCount.toNat ck cj sf.retBase sf'.retBase
            sf.frame sf'.frame rv hrv_len hsaved, hrest⟩
      obtain ⟨steps', hdone'⟩ := ih (fuel - srcPref - 1) (by omega) _ _ res m' hrel1 hrunA
      refine ⟨dstPref + (steps' + 1), runSteps_run_done h2 ?_⟩
      dsimp only [run]
      rw [hst'A]
      dsimp only [execCore]
      rw [hstkEq2, ← hres]
      exact hdone'

/-- Top-level `RB64.init` → `RB64.run` forward simulation derived from `ProgSimSpec`. -/
theorem ProgSimSpec.sim_init {P P' : Prog} (spec : ProgSimSpec P P')
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : run P fuel (init P entry args m) = .done res m') :
    ∃ steps, run P' steps (init P' entry args m) = .done res m' := by
  have hfind_eq : P'.findFn entry = P.findFn entry := by
    unfold Prog.findFn; rw [spec.fnNames_eq]
  cases hfind : P.findFn entry with
  | none =>
    have hinit : init P entry args m =
        { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] } := by
      simp [init, hfind]
    rw [hinit] at hrun
    cases fuel with
    | zero => cases hrun
    | succ fuel' =>
      dsimp only [run, step] at hrun
      rw [Array.getElem?_eq_none (Nat.le_refl _)] at hrun
      cases hrun
  | some idx =>
    cases hfn : P.fns[idx]? with
    | none =>
      have hinit : init P entry args m =
          { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] } := by
        simp [init, hfind, hfn]
      rw [hinit] at hrun
      cases fuel with
      | zero => cases hrun
      | succ fuel' =>
        dsimp only [run, step] at hrun
        rw [Array.getElem?_eq_none (Nat.le_refl _)] at hrun
        cases hrun
    | some fn =>
      have hidx : idx < P.fns.size := by
        rcases Nat.lt_or_ge idx P.fns.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hfn; cases hfn
      have hfn_eq : P.fns[idx] = fn := by
        rw [Array.getElem?_eq_getElem hidx] at hfn; exact Option.some.inj hfn
      have hfn' : P'.fns[idx]? = some (P'.fns[idx]'(spec.fns_size ▸ hidx)) :=
        Array.getElem?_eq_getElem (spec.fns_size ▸ hidx)
      have hinit : init P entry args m =
          { pc := fn.entry.toNat, frame := AVM.initFrame fn.numSlots.toNat args,
            retCount := fn.retCount.toNat, mem := m, stk := [] } := by
        simp [init, hfind, hfn]
      have hinit' : init P' entry args m =
          { pc := (P'.fns[idx]'(spec.fns_size ▸ hidx)).entry.toNat,
            frame := AVM.initFrame (P'.fns[idx]'(spec.fns_size ▸ hidx)).numSlots.toNat args,
            retCount := (P'.fns[idx]'(spec.fns_size ▸ hidx)).retCount.toNat,
            mem := m, stk := [] } := by
        simp [init, hfind_eq, hfind, hfn']
      rw [hinit] at hrun; rw [hinit']
      refine spec.sim_run fuel
        { pc := fn.entry.toNat, frame := AVM.initFrame fn.numSlots.toNat args,
          retCount := fn.retCount.toNat, mem := m, stk := [] }
        { pc := (P'.fns[idx]'(spec.fns_size ▸ hidx)).entry.toNat,
          frame := AVM.initFrame (P'.fns[idx]'(spec.fns_size ▸ hidx)).numSlots.toNat args,
          retCount := (P'.fns[idx]'(spec.fns_size ▸ hidx)).retCount.toNat,
          mem := m, stk := [] }
        res m'
        ⟨idx, hidx, 0, 0, (spec.codeLen_pos idx hidx).1, (spec.codeLen_pos idx hidx).2,
          ?_, ?_, ?_, ?_, rfl, ?_, StackRel.nil⟩ hrun
      · dsimp only; rw [hfn_eq, Nat.add_zero]
      · dsimp only; rw [Nat.add_zero]
      · dsimp only; rw [hfn_eq]
      · dsimp only; exact congrArg UInt16.toNat (spec.fn_sig idx hidx).2
      · dsimp only; rw [← hfn_eq]; exact spec.init_ok idx hidx args

end LeanQbe.T.FastInterp.RB64
