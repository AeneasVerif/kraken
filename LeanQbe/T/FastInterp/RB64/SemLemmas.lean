/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Core RB64 Semantic Lemmas (`LeanQbe.T.FastInterp.RB64.SemLemmas`)

Provides foundational `<= std3` structural lemmas for `RB64.Sem` shared by PR1 (`Lower*Lemmas`),
PR2 (`Op*Lemmas`), and PR3 (`Code/Wf/Rel/Sound*Lemmas`):
* `run` composition and fuel monotonicity (`run_add`, `run_done_mono`, `run_trap_mono`)
* `ReachIn` combinators (`reachIn_zero`, `reachIn_step`, `reachIn_trans`, `reachIn_run_done`)
* `CodeSliceAt` algebra (`codeSliceAt_append`, `codeSliceAt_getElem?`, `codeSliceAt_cons`)
* `Prog.wf` / `wfRange` / `Prog.closed` extraction (`prog_wf_fn_props`, `wfRange_getElem`,
  `closed_next_in_range`)
* `FrameAgreeBelow` frame-agreement lemmas for window-private scratch slots `[privBase, numSlots)`
* Per-instruction `step_of_codeAt_*` unfolding lemmas across all 81 `RB64.Instr` constructors.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. `run` and `ReachIn` Lemmas -/

theorem run_zero (P : Prog) (s : AVM.State) : run P 0 s = .outOfFuel := rfl

theorem run_succ (P : Prog) (fuel : Nat) (s : AVM.State) :
    run P (fuel + 1) s =
      match step P s with
      | .next s' => run P fuel s'
      | .done res m => .done res m
      | .trap => .trap := rfl

theorem run_step_next {P : Prog} {fuel : Nat} {s s' : AVM.State}
    (h : step P s = .next s') : run P (fuel + 1) s = run P fuel s' := by
  simp [run, h]

theorem run_step_done {P : Prog} {fuel : Nat} {s : AVM.State}
    {res : List UInt64} {m : Mem 64} (h : step P s = .done res m) :
    run P (fuel + 1) s = .done res m := by
  simp [run, h]

theorem run_step_trap {P : Prog} {fuel : Nat} {s : AVM.State}
    (h : step P s = .trap) : run P (fuel + 1) s = .trap := by
  simp [run, h]

theorem run_done_mono {P : Prog} :
    ∀ {n m : Nat} {s : AVM.State} {res : List UInt64} {mem : Mem 64},
      run P n s = .done res mem → n ≤ m → run P m s = .done res mem
  | 0, _, _, _, _, h, _ => by cases h
  | n + 1, 0, _, _, _, _, hle => by omega
  | n + 1, m + 1, s, res, mem, h, hle => by
    simp only [run] at h ⊢
    cases hs : step P s with
    | next s' =>
      rw [hs] at h
      exact run_done_mono h (by omega)
    | done r' mem' =>
      rw [hs] at h
      exact h
    | trap =>
      rw [hs] at h
      cases h

theorem run_trap_mono {P : Prog} :
    ∀ {n m : Nat} {s : AVM.State},
      run P n s = .trap → n ≤ m → run P m s = .trap
  | 0, _, _, h, _ => by cases h
  | n + 1, 0, _, _, hle => by omega
  | n + 1, m + 1, s, h, hle => by
    simp only [run] at h ⊢
    cases hs : step P s with
    | next s' =>
      rw [hs] at h
      exact run_trap_mono h (by omega)
    | done _ _ =>
      rw [hs] at h
      cases h
    | trap => rfl

theorem run_add {P : Prog} :
    ∀ {k n : Nat} {s1 s2 : AVM.State},
      ReachIn P k s1 s2 → run P (k + n) s1 = run P n s2 :=
  fun hr => hr _

theorem reachIn_zero (P : Prog) (s : AVM.State) : ReachIn P 0 s s := by
  intro n; simp

theorem reachIn_step {P : Prog} {s1 s2 : AVM.State} (h : step P s1 = .next s2) :
    ReachIn P 1 s1 s2 := by
  intro n
  rw [Nat.add_comm, run, h]

theorem reachIn_trans {P : Prog} {k1 k2 : Nat} {s1 s2 s3 : AVM.State}
    (h1 : ReachIn P k1 s1 s2) (h2 : ReachIn P k2 s2 s3) :
    ReachIn P (k1 + k2) s1 s3 := by
  intro n
  rw [Nat.add_assoc, h1 (k2 + n), h2 n]

theorem reachIn_of_eq {P : Prog} {k : Nat} {s1 s2 s3 : AVM.State}
    (h1 : ReachIn P k s1 s2) (h2 : s2 = s3) : ReachIn P k s1 s3 := by
  subst h2; exact h1

theorem reachIn_run {P : Prog} {k n : Nat} {s1 s2 : AVM.State} {r : AVM.RunResult}
    (hr : ReachIn P k s1 s2) (hrun : run P n s2 = r) : run P (k + n) s1 = r :=
  (hr n).trans hrun

theorem reachIn_run_done {P : Prog} {k n : Nat} {s1 s2 : AVM.State}
    {res : List UInt64} {m : Mem 64}
    (hr : ReachIn P k s1 s2) (hrun : run P n s2 = .done res m) :
    ∃ total, run P total s1 = .done res m :=
  ⟨k + n, (hr n).trans hrun⟩

theorem reachIn_done_step {P : Prog} {k : Nat} {s1 s2 : AVM.State}
    {res : List UInt64} {m : Mem 64}
    (hr : ReachIn P k s1 s2) (hdone : step P s2 = .done res m) :
    run P (k + 1) s1 = .done res m :=
  (hr 1).trans (run_step_done hdone)

/-! ## 2. `CodeSliceAt` Lemmas -/

theorem codeSliceAt_nil (code : Array Instr) (base : Nat) :
    CodeSliceAt code base [] := by
  intro k hk; cases hk

theorem codeSliceAt_singleton {code : Array Instr} {base : Nat} {ins : Instr}
    (h : code[base]? = some ins) : CodeSliceAt code base [ins] := by
  intro k hk
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  simpa using h

theorem codeSliceAt_head {code : Array Instr} {base : Nat} {ins : Instr} {rest : List Instr}
    (h : CodeSliceAt code base (ins :: rest)) : code[base]? = some ins := by
  have h0 := h 0 (by simp)
  simpa using h0

theorem codeSliceAt_cons {code : Array Instr} {base : Nat} {ins : Instr} {rest : List Instr} :
    CodeSliceAt code base (ins :: rest) ↔
      code[base]? = some ins ∧ CodeSliceAt code (base + 1) rest := by
  constructor
  · intro h
    refine ⟨codeSliceAt_head h, fun k hk => ?_⟩
    have h1 := h (k + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
  · rintro ⟨h0, hrest⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have h1 := hrest k' hk'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1

theorem codeSliceAt_append {code : Array Instr} {base : Nat} {xs ys : List Instr} :
    CodeSliceAt code base (xs ++ ys) ↔
      CodeSliceAt code base xs ∧ CodeSliceAt code (base + xs.length) ys := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have h1 := h k (by rw [List.length_append]; omega)
      rwa [List.getElem?_append_left hk] at h1
    · have h1 := h (xs.length + k) (by rw [List.length_append]; omega)
      rw [← Nat.add_assoc] at h1
      rw [List.getElem?_append_right (Nat.le_add_right xs.length k)] at h1
      simpa using h1
  · rintro ⟨hx, hy⟩ k hk
    rw [List.length_append] at hk
    by_cases hlt : k < xs.length
    · rw [List.getElem?_append_left hlt]
      exact hx k hlt
    · have hge : xs.length ≤ k := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge]
      have h1 := hy (k - xs.length) (by omega)
      rwa [show base + xs.length + (k - xs.length) = base + k by omega] at h1

theorem codeSliceAt_getElem? {code : Array Instr} {base : Nat} {insns : List Instr} {k : Nat}
    (h : CodeSliceAt code base insns) (hk : k < insns.length) :
    code[base + k]? = insns[k]? :=
  h k hk

/-! ## 3. `init`, `Prog.wf`, `wfRange`, and `Prog.closed` Lemmas -/

theorem init_of_findFn {P : Prog} {entry : String} {idx : Nat} {fn : FnInfo}
    (hfind : P.findFn entry = some idx) (hfn : P.fns[idx]? = some fn)
    (args : List UInt64) (m : Mem 64) :
    init P entry args m =
      { pc := fn.entry.toNat
        frame := AVM.initFrame fn.numSlots.toNat args
        retCount := fn.retCount.toNat
        mem := m
        stk := [] } := by
  simp [init, hfind, hfn]

theorem init_of_findFn_none {P : Prog} {entry : String}
    (hfind : P.findFn entry = none) (args : List UInt64) (m : Mem 64) :
    init P entry args m =
      { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] } := by
  simp [init, hfind]

private theorem array_all_mem_rb64 {α : Type} {xs : Array α} {p : α → Bool}
    (h : xs.all p = true) {x : α} (hx : x ∈ xs.toList) : p x = true := by
  have hl : xs.toList.all p = true := by simpa [Array.all_toList] using h
  exact List.all_eq_true.mp hl x hx

theorem prog_wf_fn_props {P : Prog} {fn : FnInfo}
    (hwf : P.wf = true) (hfn : fn ∈ P.fns.toList) :
    P.code.size < 2 ^ 32 ∧
    0 < fn.codeLen.toNat ∧
    fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size ∧
    fn.arity.toNat ≤ fn.privBase.toNat ∧
    fn.privBase.toNat ≤ fn.numSlots.toNat ∧
    wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true := by
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true] at hwf
  obtain ⟨⟨⟨⟨_, hcsz⟩, _⟩, _⟩, hall⟩ := hwf
  have hfn_wf := array_all_mem_rb64 hall hfn
  simp only [Bool.and_eq_true] at hfn_wf
  obtain ⟨⟨⟨⟨hlen, hbound⟩, har⟩, hpb⟩, hwfr⟩ := hfn_wf
  exact ⟨decide_eq_true_eq.mp hcsz, decide_eq_true_eq.mp hlen,
    decide_eq_true_eq.mp hbound, decide_eq_true_eq.mp har,
    decide_eq_true_eq.mp hpb, hwfr⟩

theorem prog_closed_fn {P : Prog} {fn : FnInfo}
    (hclosed : P.closed = true) (hfn : fn ∈ P.fns.toList) :
    FnInfo.closed P.code fn = true :=
  array_all_mem_rb64 hclosed hfn

theorem wfRange_getElem {code : Array Instr} {fns : Array FnInfo} {fn : FnInfo} :
    ∀ (start count pc : Nat),
      wfRange code fns fn start count = true →
      start ≤ pc → pc < start + count →
      ∃ ins, code[pc]? = some ins ∧ ins.wf fns fn = true
  | _, 0, _, _, hle, hlt => by omega
  | start, k + 1, pc, hwfr, hle, hlt => by
    unfold wfRange at hwfr
    cases hget : code[start]? with
    | none => simp [hget] at hwfr
    | some ins =>
      simp only [hget, Bool.and_eq_true] at hwfr
      by_cases heq : pc = start
      · subst heq; exact ⟨ins, hget, hwfr.1⟩
      · exact wfRange_getElem (start + 1) k pc hwfr.2 (by omega) (by omega)

theorem closed_next_in_range {P : Prog} {fn : FnInfo} {pc : Nat} {ins : Instr}
    (hclosed : FnInfo.closed P.code fn = true)
    (hlen : 0 < fn.codeLen.toNat)
    (_hle : fn.entry.toNat ≤ pc) (hlt : pc < fn.entry.toNat + fn.codeLen.toNat)
    (hget : P.code[pc]? = some ins) (hnot : ins.isTerminator = false) :
    pc + 1 < fn.entry.toNat + fn.codeLen.toNat := by
  by_cases hlt' : pc + 1 < fn.entry.toNat + fn.codeLen.toNat
  · exact hlt'
  · have heq : pc = fn.entry.toNat + fn.codeLen.toNat - 1 := by omega
    unfold FnInfo.closed at hclosed
    rw [← heq, hget] at hclosed
    simp [hnot] at hclosed

/-! ## 4. `FrameAgreeBelow` Lemmas (Window-Private Scratch Support) -/

theorem frameAgreeBelow_refl {b : Nat} {f : List UInt64} (hle : b ≤ f.length) :
    FrameAgreeBelow b f f :=
  ⟨hle, hle, fun _ _ => rfl⟩

theorem frameAgreeBelow_symm {b : Nat} {f1 f2 : List UInt64}
    (h : FrameAgreeBelow b f1 f2) : FrameAgreeBelow b f2 f1 :=
  ⟨h.2.1, h.1, fun i hi => (h.2.2 i hi).symm⟩

theorem frameAgreeBelow_trans {b : Nat} {f1 f2 f3 : List UInt64}
    (h12 : FrameAgreeBelow b f1 f2) (h23 : FrameAgreeBelow b f2 f3) :
    FrameAgreeBelow b f1 f3 :=
  ⟨h12.1, h23.2.1, fun i hi => (h12.2.2 i hi).trans (h23.2.2 i hi)⟩

theorem frameAgreeBelow_frameGet {b : Nat} {f1 f2 : List UInt64}
    (h : FrameAgreeBelow b f1 f2) {s : Slot} (hs : s.toNat < b) :
    AVM.frameGet f1 s = AVM.frameGet f2 s := by
  simp only [AVM.frameGet, List.getD_eq_getElem?_getD, h.2.2 s.toNat hs]

theorem frameAgreeBelow_frameSet_both {b : Nat} {f1 f2 : List UInt64}
    (h : FrameAgreeBelow b f1 f2) (d : Slot) (v : UInt64) :
    FrameAgreeBelow b (AVM.frameSet f1 d v) (AVM.frameSet f2 d v) := by
  have hlen1 := h.1
  have hlen2 := h.2.1
  refine ⟨by rw [frameSet_length]; exact hlen1, by rw [frameSet_length]; exact hlen2,
    fun i hi => ?_⟩
  simp only [AVM.frameSet]
  by_cases hdi : d.toNat = i
  · subst hdi
    rw [List.getElem?_set_self (by omega), List.getElem?_set_self (by omega)]
  · rw [List.getElem?_set_ne hdi, List.getElem?_set_ne hdi]
    exact h.2.2 i hi

theorem frameAgreeBelow_frameSet_ge_left {b : Nat} {f1 f2 : List UInt64}
    (h : FrameAgreeBelow b f1 f2) {s : Slot} (hs : b ≤ s.toNat) (v : UInt64) :
    FrameAgreeBelow b (AVM.frameSet f1 s v) f2 := by
  refine ⟨by rw [frameSet_length]; exact h.1, h.2.1, fun i hi => ?_⟩
  simp only [AVM.frameSet]
  rw [List.getElem?_set_ne (by omega)]
  exact h.2.2 i hi

theorem frameAgreeBelow_frameSet_ge_right {b : Nat} {f1 f2 : List UInt64}
    (h : FrameAgreeBelow b f1 f2) {s : Slot} (hs : b ≤ s.toNat) (v : UInt64) :
    FrameAgreeBelow b f1 (AVM.frameSet f2 s v) :=
  frameAgreeBelow_symm (frameAgreeBelow_frameSet_ge_left (frameAgreeBelow_symm h) hs v)

theorem frameAgreeBelow_readSlice {b : Nat} {f1 f2 : List UInt64}
    (h : FrameAgreeBelow b f1 f2) :
    ∀ (base count : Nat), base + count ≤ b →
      AVM.readSlice f1 base count = AVM.readSlice f2 base count
  | _, 0, _ => rfl
  | base, k + 1, hle => by
    simp only [AVM.readSlice]
    congr 1
    · simp only [List.getD_eq_getElem?_getD, h.2.2 base (by omega)]
    · exact frameAgreeBelow_readSlice h (base + 1) k (by omega)

theorem frameAgreeBelow_writeSlice {b : Nat} :
    ∀ (xs : List UInt64) {f1 f2 : List UInt64} (base : Nat),
      FrameAgreeBelow b f1 f2 →
      FrameAgreeBelow b (AVM.writeSlice f1 base xs) (AVM.writeSlice f2 base xs)
  | [], _, _, _, h => h
  | v :: vs, f1, f2, base, h => by
    have hlen1 := h.1
    have hlen2 := h.2.1
    simp only [AVM.writeSlice]
    apply frameAgreeBelow_writeSlice vs (base + 1)
    refine ⟨by rw [List.length_set]; exact hlen1, by rw [List.length_set]; exact hlen2, ?_⟩
    intro i hi
    by_cases hbi : base = i
    · subst hbi
      rw [List.getElem?_set_self (by omega), List.getElem?_set_self (by omega)]
    · rw [List.getElem?_set_ne hbi, List.getElem?_set_ne hbi]
      exact h.2.2 i hi

theorem frameAgreeBelow_initFrame {b n1 n2 : Nat} (args : List UInt64)
    (h1 : b ≤ n1) (h2 : b ≤ n2) :
    FrameAgreeBelow b (AVM.initFrame n1 args) (AVM.initFrame n2 args) := by
  refine ⟨by rw [initFrame_length]; exact h1, by rw [initFrame_length]; exact h2, fun i hi => ?_⟩
  simp only [AVM.initFrame]
  by_cases hlt : i < args.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
  · have hge : args.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega),
      List.getElem?_replicate, List.getElem?_replicate]
    simp only [List.length_take]
    have hlt1 : i - min n1 args.length < n1 - args.length := by omega
    have hlt2 : i - min n2 args.length < n2 - args.length := by omega
    simp [hlt1, hlt2]

/-! ## 5. Single-Step Unfolding Lemmas (`step_of_codeAt_*`) -/

theorem step_of_codeAt_none {P : Prog} {s : AVM.State}
    (h : P.code[s.pc]? = none) : step P s = .trap := by
  simp [step, h]

theorem step_of_codeAt_trap {P : Prog} {s : AVM.State}
    (h : P.code[s.pc]? = some .trap) : step P s = .trap := by
  simp [step, h]

theorem step_of_codeAt_mov {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.mov d a)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a) } := by
  simp [step, h]

theorem step_of_codeAt_movi {P : Prog} {s : AVM.State} {d : Slot} {imm : UInt64}
    (h : P.code[s.pc]? = some (.movi d imm)) :
    step P s = .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d imm } := by
  simp [step, h]

theorem step_of_codeAt_add {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.add d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a + AVM.frameGet s.frame b) } := by
  simp [step, h]

theorem step_of_codeAt_sub {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.sub d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a - AVM.frameGet s.frame b) } := by
  simp [step, h]

theorem step_of_codeAt_and {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.and d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a &&& AVM.frameGet s.frame b) } := by
  simp [step, h]

theorem step_of_codeAt_or {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.or d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a ||| AVM.frameGet s.frame b) } := by
  simp [step, h]

theorem step_of_codeAt_xor {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.xor d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a ^^^ AVM.frameGet s.frame b) } := by
  simp [step, h]

theorem step_of_codeAt_sll {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.sll d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (AVM.frameGet s.frame a <<< (AVM.frameGet s.frame b &&& 63)) } := by
  simp [step, h]

theorem step_of_codeAt_srl {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.srl d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (AVM.frameGet s.frame a >>> (AVM.frameGet s.frame b &&& 63)) } := by
  simp [step, h]

theorem step_of_codeAt_sra {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.sra d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (evalSra64 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)) } := by
  simp [step, h]

theorem step_of_codeAt_mul {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.mul d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a * AVM.frameGet s.frame b) } := by
  simp [step, h]

theorem step_of_codeAt_rol {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.rol d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (evalRol64 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)) } := by
  simp [step, h]

theorem step_of_codeAt_ror {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.ror d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (evalRor64 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)) } := by
  simp [step, h]

theorem step_of_codeAt_slt {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.slt d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (if (AVM.frameGet s.frame a).toInt64 < (AVM.frameGet s.frame b).toInt64
         then 1 else 0) } := by
  simp [step, h]

theorem step_of_codeAt_sltu {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.sltu d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (if AVM.frameGet s.frame a < AVM.frameGet s.frame b then 1 else 0) } := by
  simp [step, h]

theorem step_of_codeAt_seq {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.seq d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (if AVM.frameGet s.frame a == AVM.frameGet s.frame b then 1 else 0) } := by
  simp [step, h]

theorem step_of_codeAt_sne {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.sne d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (if AVM.frameGet s.frame a != AVM.frameGet s.frame b then 1 else 0) } := by
  simp [step, h]

theorem step_of_codeAt_addzw {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.addzw d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        ((AVM.frameGet s.frame a + AVM.frameGet s.frame b) &&& mask32) } := by
  simp [step, h]

theorem step_of_codeAt_subzw {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.subzw d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        ((AVM.frameGet s.frame a - AVM.frameGet s.frame b) &&& mask32) } := by
  simp [step, h]

theorem step_of_codeAt_mulzw {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.mulzw d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        ((AVM.frameGet s.frame a * AVM.frameGet s.frame b) &&& mask32) } := by
  simp [step, h]

theorem step_of_codeAt_sllzw {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.sllzw d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        ((AVM.frameGet s.frame a <<< (AVM.frameGet s.frame b &&& 31)) &&& mask32) } := by
  simp [step, h]

theorem step_of_codeAt_srazw {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.srazw d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (evalSrazw (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)) } := by
  simp [step, h]

theorem step_of_codeAt_srlzw_ok {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.srlzw d a b)) (hcan : AVM.frameGet s.frame a ≤ mask32) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (AVM.frameGet s.frame a >>> (AVM.frameGet s.frame b &&& 31)) } := by
  simp [step, h, hcan]

theorem step_of_codeAt_srlzw_trap {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.srlzw d a b)) (hbad : ¬ AVM.frameGet s.frame a ≤ mask32) :
    step P s = .trap := by
  simp [step, h, hbad]

theorem step_of_codeAt_addi {P : Prog} {s : AVM.State} {d a : Slot} {imm : UInt64}
    (h : P.code[s.pc]? = some (.addi d a imm)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a + imm) } := by
  simp [step, h]

theorem step_of_codeAt_andi {P : Prog} {s : AVM.State} {d a : Slot} {imm : UInt64}
    (h : P.code[s.pc]? = some (.andi d a imm)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a &&& imm) } := by
  simp [step, h]

theorem step_of_codeAt_ori {P : Prog} {s : AVM.State} {d a : Slot} {imm : UInt64}
    (h : P.code[s.pc]? = some (.ori d a imm)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a ||| imm) } := by
  simp [step, h]

theorem step_of_codeAt_xori {P : Prog} {s : AVM.State} {d a : Slot} {imm : UInt64}
    (h : P.code[s.pc]? = some (.xori d a imm)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a ^^^ imm) } := by
  simp [step, h]

theorem step_of_codeAt_slti {P : Prog} {s : AVM.State} {d a : Slot} {imm : UInt64}
    (h : P.code[s.pc]? = some (.slti d a imm)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (if (AVM.frameGet s.frame a).toInt64 < imm.toInt64 then 1 else 0) } := by
  simp [step, h]

theorem step_of_codeAt_sltiu {P : Prog} {s : AVM.State} {d a : Slot} {imm : UInt64}
    (h : P.code[s.pc]? = some (.sltiu d a imm)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (if AVM.frameGet s.frame a < imm then 1 else 0) } := by
  simp [step, h]

theorem step_of_codeAt_addizw {P : Prog} {s : AVM.State} {d a : Slot} {imm : UInt64}
    (h : P.code[s.pc]? = some (.addizw d a imm)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d ((AVM.frameGet s.frame a + imm) &&& mask32) } := by
  simp [step, h]

theorem step_of_codeAt_sllizw {P : Prog} {s : AVM.State} {d a : Slot} {amt : UInt8}
    (h : P.code[s.pc]? = some (.sllizw d a amt)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        ((AVM.frameGet s.frame a <<< (amt &&& 31).toUInt64) &&& mask32) } := by
  simp [step, h]

theorem step_of_codeAt_sraizw {P : Prog} {s : AVM.State} {d a : Slot} {amt : UInt8}
    (h : P.code[s.pc]? = some (.sraizw d a amt)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (evalSraizw amt (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_srlizw_ok {P : Prog} {s : AVM.State} {d a : Slot} {amt : UInt8}
    (h : P.code[s.pc]? = some (.srlizw d a amt)) (hcan : AVM.frameGet s.frame a ≤ mask32) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a >>> (amt &&& 31).toUInt64) } := by
  simp [step, h, hcan]

theorem step_of_codeAt_srlizw_trap {P : Prog} {s : AVM.State} {d a : Slot} {amt : UInt8}
    (h : P.code[s.pc]? = some (.srlizw d a amt)) (hbad : ¬ AVM.frameGet s.frame a ≤ mask32) :
    step P s = .trap := by
  simp [step, h, hbad]

theorem step_of_codeAt_slli {P : Prog} {s : AVM.State} {d a : Slot} {amt : UInt8}
    (h : P.code[s.pc]? = some (.slli d a amt)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a <<< (amt &&& 63).toUInt64) } := by
  simp [step, h]

theorem step_of_codeAt_srli {P : Prog} {s : AVM.State} {d a : Slot} {amt : UInt8}
    (h : P.code[s.pc]? = some (.srli d a amt)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a >>> (amt &&& 63).toUInt64) } := by
  simp [step, h]

theorem step_of_codeAt_srai {P : Prog} {s : AVM.State} {d a : Slot} {amt : UInt8}
    (h : P.code[s.pc]? = some (.srai d a amt)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (evalSrai64 amt (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_rori {P : Prog} {s : AVM.State} {d a : Slot} {amt : UInt8}
    (h : P.code[s.pc]? = some (.rori d a amt)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d (evalRori64 amt (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_neg {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.neg d a)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (0 - AVM.frameGet s.frame a) } := by
  simp [step, h]

theorem step_of_codeAt_not {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.not d a)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (~~~ AVM.frameGet s.frame a) } := by
  simp [step, h]

theorem step_of_codeAt_sextb {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.sextb d a)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (sext8U (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_sexth {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.sexth d a)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (sext16U (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_sextw {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.sextw d a)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (sext32U (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_zexth {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.zexth d a)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (zext16 (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_zextw {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.zextw d a)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (zext32 (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_clz {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.clz d a)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (clz64 (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_ctz {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.ctz d a)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (ctz64 (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_cpop {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.cpop d a)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (popcnt64 (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_rev8 {P : Prog} {s : AVM.State} {d a : Slot}
    (h : P.code[s.pc]? = some (.rev8 d a)) :
    step P s = .next { s with
      pc := s.pc + 1, frame := AVM.frameSet s.frame d (bswap64 (AVM.frameGet s.frame a)) } := by
  simp [step, h]

theorem step_of_codeAt_udivt {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.udivt d a b)) :
    step P s =
      if AVM.frameGet s.frame b == 0 then .trap
      else .next { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a / AVM.frameGet s.frame b) } := by
  simp [step, h]

theorem step_of_codeAt_uremt {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.uremt d a b)) :
    step P s =
      if AVM.frameGet s.frame b == 0 then .trap
      else .next { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a % AVM.frameGet s.frame b) } := by
  simp [step, h]

theorem step_of_codeAt_sdivt {P : Prog} {s : AVM.State} {d a b : Slot}
    {sh : UInt8} {m : UInt64} (h : P.code[s.pc]? = some (.sdivt d a b sh m)) :
    step P s =
      match evalSdiv sh m (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
      | none => .trap
      | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } := by
  simp only [step, h]
  cases evalSdiv sh m (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) <;> rfl

theorem step_of_codeAt_sremt {P : Prog} {s : AVM.State} {d a b : Slot}
    {sh : UInt8} {m : UInt64} (h : P.code[s.pc]? = some (.sremt d a b sh m)) :
    step P s =
      match evalSrem sh m (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
      | none => .trap
      | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } := by
  simp only [step, h]
  cases evalSrem sh m (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) <;> rfl

theorem step_of_codeAt_udivz {P : Prog} {s : AVM.State} {d a b : Slot}
    (h : P.code[s.pc]? = some (.udivz d a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (if AVM.frameGet s.frame b == 0 then 0
         else AVM.frameGet s.frame a / AVM.frameGet s.frame b) } := by
  simp [step, h]

theorem step_of_codeAt_sdivz {P : Prog} {s : AVM.State} {d a b : Slot}
    {sh : UInt8} {m : UInt64} (h : P.code[s.pc]? = some (.sdivz d a b sh m)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (evalSdiv0 sh m (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)) } := by
  simp [step, h]

theorem step_of_codeAt_lbu {P : Prog} {s : AVM.State} {d b : Slot} {disp : UInt64}
    (h : P.code[s.pc]? = some (.lbu d b disp)) :
    step P s =
      match AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + disp) 0xff with
      | none => .trap
      | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } := by
  simp only [step, h]
  cases AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + disp) 0xff <;> rfl

theorem step_of_codeAt_lhu {P : Prog} {s : AVM.State} {d b : Slot} {disp : UInt64}
    (h : P.code[s.pc]? = some (.lhu d b disp)) :
    step P s =
      match AVM.memLoad s.mem 2 false (AVM.frameGet s.frame b + disp) 0xffff with
      | none => .trap
      | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } := by
  simp only [step, h]
  cases AVM.memLoad s.mem 2 false (AVM.frameGet s.frame b + disp) 0xffff <;> rfl

theorem step_of_codeAt_lwu {P : Prog} {s : AVM.State} {d b : Slot} {disp : UInt64}
    (h : P.code[s.pc]? = some (.lwu d b disp)) :
    step P s =
      match AVM.memLoad s.mem 4 false (AVM.frameGet s.frame b + disp) mask32 with
      | none => .trap
      | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } := by
  simp only [step, h]
  cases AVM.memLoad s.mem 4 false (AVM.frameGet s.frame b + disp) mask32 <;> rfl

theorem step_of_codeAt_ld {P : Prog} {s : AVM.State} {d b : Slot} {disp : UInt64}
    (h : P.code[s.pc]? = some (.ld d b disp)) :
    step P s =
      match AVM.memLoad s.mem 8 false (AVM.frameGet s.frame b + disp) mask64 with
      | none => .trap
      | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v } := by
  simp only [step, h]
  cases AVM.memLoad s.mem 8 false (AVM.frameGet s.frame b + disp) mask64 <;> rfl

theorem step_of_codeAt_lb {P : Prog} {s : AVM.State} {d b : Slot} {disp : UInt64}
    (h : P.code[s.pc]? = some (.lb d b disp)) :
    step P s =
      match AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + disp) 0xff with
      | none => .trap
      | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d (sext8U v) } := by
  simp only [step, h]
  cases AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + disp) 0xff <;> rfl

theorem step_of_codeAt_lh {P : Prog} {s : AVM.State} {d b : Slot} {disp : UInt64}
    (h : P.code[s.pc]? = some (.lh d b disp)) :
    step P s =
      match AVM.memLoad s.mem 2 false (AVM.frameGet s.frame b + disp) 0xffff with
      | none => .trap
      | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d (sext16U v) } := by
  simp only [step, h]
  cases AVM.memLoad s.mem 2 false (AVM.frameGet s.frame b + disp) 0xffff <;> rfl

theorem step_of_codeAt_lw {P : Prog} {s : AVM.State} {d b : Slot} {disp : UInt64}
    (h : P.code[s.pc]? = some (.lw d b disp)) :
    step P s =
      match AVM.memLoad s.mem 4 false (AVM.frameGet s.frame b + disp) mask32 with
      | none => .trap
      | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d (sext32U v) } := by
  simp only [step, h]
  cases AVM.memLoad s.mem 4 false (AVM.frameGet s.frame b + disp) mask32 <;> rfl

theorem step_of_codeAt_sb {P : Prog} {s : AVM.State} {v b : Slot} {disp : UInt64}
    (h : P.code[s.pc]? = some (.sb v b disp)) :
    step P s =
      match AVM.memStore s.mem 1 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
      | none => .trap
      | some m' => .next { s with pc := s.pc + 1, mem := m' } := by
  simp only [step, h]
  cases AVM.memStore s.mem 1 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) <;> rfl

theorem step_of_codeAt_sh {P : Prog} {s : AVM.State} {v b : Slot} {disp : UInt64}
    (h : P.code[s.pc]? = some (.sh v b disp)) :
    step P s =
      match AVM.memStore s.mem 2 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
      | none => .trap
      | some m' => .next { s with pc := s.pc + 1, mem := m' } := by
  simp only [step, h]
  cases AVM.memStore s.mem 2 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) <;> rfl

theorem step_of_codeAt_sw {P : Prog} {s : AVM.State} {v b : Slot} {disp : UInt64}
    (h : P.code[s.pc]? = some (.sw v b disp)) :
    step P s =
      match AVM.memStore s.mem 4 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
      | none => .trap
      | some m' => .next { s with pc := s.pc + 1, mem := m' } := by
  simp only [step, h]
  cases AVM.memStore s.mem 4 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) <;> rfl

theorem step_of_codeAt_sd {P : Prog} {s : AVM.State} {v b : Slot} {disp : UInt64}
    (h : P.code[s.pc]? = some (.sd v b disp)) :
    step P s =
      match AVM.memStore s.mem 8 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
      | none => .trap
      | some m' => .next { s with pc := s.pc + 1, mem := m' } := by
  simp only [step, h]
  cases AVM.memStore s.mem 8 (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) <;> rfl

theorem step_of_codeAt_jmp {P : Prog} {s : AVM.State} {tgt : UInt32}
    (h : P.code[s.pc]? = some (.jmp tgt)) :
    step P s = .next { s with pc := tgt.toNat } := by
  simp [step, h]

theorem step_of_codeAt_beqz {P : Prog} {s : AVM.State} {c : Slot} {tgt : UInt32}
    (h : P.code[s.pc]? = some (.beqz c tgt)) :
    step P s = .next { s with
      pc := if AVM.frameGet s.frame c == 0 then tgt.toNat else s.pc + 1 } := by
  simp [step, h]

theorem step_of_codeAt_bnez {P : Prog} {s : AVM.State} {c : Slot} {tgt : UInt32}
    (h : P.code[s.pc]? = some (.bnez c tgt)) :
    step P s = .next { s with
      pc := if AVM.frameGet s.frame c != 0 then tgt.toNat else s.pc + 1 } := by
  simp [step, h]

theorem step_of_codeAt_beq {P : Prog} {s : AVM.State} {a b : Slot} {tgt : UInt32}
    (h : P.code[s.pc]? = some (.beq a b tgt)) :
    step P s = .next { s with
      pc := if AVM.frameGet s.frame a == AVM.frameGet s.frame b then tgt.toNat else s.pc + 1 } := by
  simp [step, h]

theorem step_of_codeAt_bne {P : Prog} {s : AVM.State} {a b : Slot} {tgt : UInt32}
    (h : P.code[s.pc]? = some (.bne a b tgt)) :
    step P s = .next { s with
      pc := if AVM.frameGet s.frame a != AVM.frameGet s.frame b then tgt.toNat else s.pc + 1 } := by
  simp [step, h]

theorem step_of_codeAt_blt {P : Prog} {s : AVM.State} {a b : Slot} {tgt : UInt32}
    (h : P.code[s.pc]? = some (.blt a b tgt)) :
    step P s = .next { s with
      pc := if (AVM.frameGet s.frame a).toInt64 < (AVM.frameGet s.frame b).toInt64
            then tgt.toNat else s.pc + 1 } := by
  simp [step, h]

theorem step_of_codeAt_bge {P : Prog} {s : AVM.State} {a b : Slot} {tgt : UInt32}
    (h : P.code[s.pc]? = some (.bge a b tgt)) :
    step P s = .next { s with
      pc := if (AVM.frameGet s.frame a).toInt64 ≥ (AVM.frameGet s.frame b).toInt64
            then tgt.toNat else s.pc + 1 } := by
  simp [step, h]

theorem step_of_codeAt_bltu {P : Prog} {s : AVM.State} {a b : Slot} {tgt : UInt32}
    (h : P.code[s.pc]? = some (.bltu a b tgt)) :
    step P s = .next { s with
      pc := if AVM.frameGet s.frame a < AVM.frameGet s.frame b then tgt.toNat else s.pc + 1 } := by
  simp [step, h]

theorem step_of_codeAt_bgeu {P : Prog} {s : AVM.State} {a b : Slot} {tgt : UInt32}
    (h : P.code[s.pc]? = some (.bgeu a b tgt)) :
    step P s = .next { s with
      pc := if AVM.frameGet s.frame a ≥ AVM.frameGet s.frame b then tgt.toNat else s.pc + 1 } := by
  simp [step, h]

theorem step_of_codeAt_select {P : Prog} {s : AVM.State} {d c a b : Slot}
    (h : P.code[s.pc]? = some (.select d c a b)) :
    step P s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d
        (if AVM.frameGet s.frame c != 0 then AVM.frameGet s.frame a
         else AVM.frameGet s.frame b) } := by
  simp [step, h]

theorem step_of_codeAt_addc {P : Prog} {s : AVM.State} {d0 d1 a b c : Slot}
    (h : P.code[s.pc]? = some (.addc d0 d1 a b c)) :
    step P s =
      let (r0, r1) := evalAddc 64 mask64
        (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) (AVM.frameGet s.frame c)
      .next { s with
        pc := s.pc + 1
        frame := AVM.frameSet (AVM.frameSet s.frame d0 r0) d1 r1 } := by
  simp [step, h]

theorem step_of_codeAt_subb {P : Prog} {s : AVM.State} {d0 d1 a b c : Slot}
    (h : P.code[s.pc]? = some (.subb d0 d1 a b c)) :
    step P s =
      let (r0, r1) := evalSubb mask64
        (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) (AVM.frameGet s.frame c)
      .next { s with
        pc := s.pc + 1
        frame := AVM.frameSet (AVM.frameSet s.frame d0 r0) d1 r1 } := by
  simp [step, h]

theorem step_of_codeAt_umulw {P : Prog} {s : AVM.State} {d0 d1 a b : Slot}
    (h : P.code[s.pc]? = some (.umulw d0 d1 a b)) :
    step P s =
      let (r0, r1) := umul64 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
      .next { s with
        pc := s.pc + 1
        frame := AVM.frameSet (AVM.frameSet s.frame d0 r0) d1 r1 } := by
  simp [step, h]

theorem step_of_codeAt_bcall {P : Prog} {s : AVM.State} {fnIdx : UInt32}
    {argBase retBase : Slot} {callee : FnInfo}
    (h : P.code[s.pc]? = some (.bcall fnIdx argBase retBase))
    (hf : P.fns[fnIdx.toNat]? = some callee) :
    step P s = .next {
      pc := callee.entry.toNat
      frame := AVM.initFrame callee.numSlots.toNat
        (AVM.readSlice s.frame argBase.toNat callee.arity.toNat)
      retCount := callee.retCount.toNat
      mem := s.mem
      stk := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩ :: s.stk } := by
  simp [step, h, hf]

theorem step_of_codeAt_bret_nil {P : Prog} {s : AVM.State} {resBase : Slot}
    (h : P.code[s.pc]? = some (.bret resBase)) (hstk : s.stk = []) :
    step P s = .done (AVM.readSlice s.frame resBase.toNat s.retCount) s.mem := by
  simp [step, h, hstk]

theorem step_of_codeAt_bret_cons {P : Prog} {s : AVM.State} {resBase : Slot}
    {saved : AVM.SavedFrame} {rest : List AVM.SavedFrame}
    (h : P.code[s.pc]? = some (.bret resBase)) (hstk : s.stk = saved :: rest) :
    step P s = .next {
      pc := saved.pc
      frame := AVM.writeSlice saved.frame saved.retBase.toNat
        (AVM.readSlice s.frame resBase.toNat s.retCount)
      retCount := saved.retCount
      mem := s.mem
      stk := rest } := by
  simp [step, h, hstk]

end LeanQbe.T.FastInterp.RB64
