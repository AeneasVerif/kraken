/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.Pack64NatDivCodec
public import LeanQbe.T.FastInterp.Pack64LimbLemmas

/-!
# Concrete Inner-Loop Lemmas for Canonical `bn_divmod` (`LeanQbe.T.FastInterp.Pack64NatDivLoops`)

Direct concrete `VM.stepSafe` proof (`<= std3`, zero `Entry` import, 32/64-bit agnostic) of
`stepPackNatDiv_sound : PackStepSpec P pcByte hi mem bank (stepPackNatDiv ...)` for canonical
relocated `bn_divmod` functions validated by `checkBnDivModCanon`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Total Register View (`reg`) & Hoare-Style Concrete Execution (`SafeExec`) -/

public theorem ite_t {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

public theorem ite_f {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

private theorem usetUInt64LE_congr {m1 m2 : ByteArray} {a1 a2 : USize} {v1 v2 : UInt64}
    {h1 : a1.toNat + 8 ≤ m1.size} {h2 : a2.toNat + 8 ≤ m2.size}
    (hm : m1 = m2) (ha : a1 = a2) (hv : v1 = v2) :
    m1.usetUInt64LE a1 v1 h1 = m2.usetUInt64LE a2 v2 h2 := by
  subst hm; subst ha; subst hv; rfl

private theorem getElem_eq_of_eq {a b : ByteArray} (hab : a = b) {i : Nat}
    (ha : i < a.size) (hb : i < b.size) : a[i]'ha = b[i]'hb := by
  subst hab; rfl

private theorem limbsNat_step (m : ByteArray) (a n : Nat) :
    limbsNat m a (n + 1) = limbAt m a + limbsNat m (a + 8) n * 2 ^ 64 := rfl

@[expose] public def reg (hi : ByteArray) (s : Slot) : UInt64 :=
  if h : s.toNat * 8 + 7 < hi.size ∧ hi.size < USize.size then
    Frame.get hi s h.1 h.2
  else 0

public theorem reg_eq_get {hi : ByteArray} {s : Slot}
    (hs : Frame.SlotOk hi s) (hhi : hi.size < USize.size) :
    reg hi s = Frame.get hi s hs hhi := by
  have h1 : s.toNat * 8 + 7 < hi.size := hs
  unfold reg; simp [h1, hhi]

public theorem reg_set_same {hi : ByteArray} {s : Slot} {v : UInt64}
    (hs : Frame.SlotOk hi s) (hhi : hi.size < USize.size) :
    reg (Frame.set hi s v hs hhi) s = v := by
  have hsz := Frame.set_size hi s v hs hhi
  have hs' : Frame.SlotOk (Frame.set hi s v hs hhi) s := by unfold Frame.SlotOk; rw [hsz]; exact hs
  rw [reg_eq_get hs' (hsz ▸ hhi), Frame.get_set_same]

public theorem reg_set_other {hi : ByteArray} {s1 s2 : Slot} {v : UInt64}
    (hne : s1 ≠ s2) (h1 : Frame.SlotOk hi s1) (hhi : hi.size < USize.size) :
    reg (Frame.set hi s1 v h1 hhi) s2 = reg hi s2 := by
  have hsz := Frame.set_size hi s1 v h1 hhi
  unfold reg
  by_cases h2 : s2.toNat * 8 + 7 < hi.size
  · have h2' : s2.toNat * 8 + 7 < (Frame.set hi s1 v h1 hhi).size := by rw [hsz]; exact h2
    simp only [h2, h2', hhi, hsz ▸ hhi, and_self, ↓reduceDIte]
    exact Frame.get_set_other hi s1 s2 v hne h1 h2 hhi
  · have h2' : ¬(s2.toNat * 8 + 7 < (Frame.set hi s1 v h1 hhi).size) := by rw [hsz]; exact h2
    simp [h2, h2']

public theorem reg_set_eq {hi : ByteArray} {s1 s2 : Slot} {v : UInt64}
    (h1 : Frame.SlotOk hi s1) (hhi : hi.size < USize.size) :
    reg (Frame.set hi s1 v h1 hhi) s2 = if s2 = s1 then v else reg hi s2 := by
  by_cases h : s2 = s1
  · subst h; simp [reg_set_same h1 hhi]
  · simp [h, reg_set_other (Ne.symm h) h1 hhi]

/-- Concrete Hoare-style execution: from any `n`-step safe halting state `s`, reaches some `s'`
in `k ≤ n` concrete `VM.stepSafe` steps satisfying `Q s'` with identical `VM.runSafeSlow`. -/
@[expose] public def SafeExec (P : Prog) (s : VM.State) (Q : VM.State → Prop) : Prop :=
  ∀ n (hn : VM.SafeHaltsIn P n s),
    ∃ (k : Nat) (s' : VM.State) (hn' : VM.SafeHaltsIn P (n - k) s'),
      k ≤ n ∧ Q s' ∧
      VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨n - k, hn'⟩ =
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩

/-- Strict-progress (`0 < k ≤ n`) variant of `SafeExec`. -/
@[expose] public def SafeExecPos (P : Prog) (s : VM.State) (Q : VM.State → Prop) : Prop :=
  ∀ n (hn : VM.SafeHaltsIn P n s),
    ∃ (k : Nat) (s' : VM.State) (hn' : VM.SafeHaltsIn P (n - k) s'),
      0 < k ∧ k ≤ n ∧ Q s' ∧
      VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨n - k, hn'⟩ =
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩

public theorem safeExec_refl {P : Prog} {s : VM.State} {Q : VM.State → Prop} (hq : Q s) :
    SafeExec P s Q := fun n hn => ⟨0, s, hn, Nat.zero_le n, hq, rfl⟩

public theorem safeExec_bind {P : Prog} {s : VM.State} {Q R : VM.State → Prop}
    (h1 : SafeExec P s Q) (h2 : ∀ s', Q s' → SafeExec P s' R) :
    SafeExec P s R := fun n hn => by
  obtain ⟨k1, s1, hn1, hk1, hq1, hrun1⟩ := h1 n hn
  obtain ⟨k2, s2, hn2, hk2, hr2, hrun2⟩ := h2 s1 hq1 (n - k1) hn1
  have hsub : n - k1 - k2 = n - (k1 + k2) := by omega
  exact ⟨k1 + k2, s2, hsub ▸ hn2, by omega, hr2, hrun2.trans hrun1⟩

public theorem safeExecPos_bind {P : Prog} {s : VM.State} {Q R : VM.State → Prop}
    (h1 : SafeExecPos P s Q) (h2 : ∀ s', Q s' → SafeExec P s' R) :
    SafeExecPos P s R := fun n hn => by
  obtain ⟨k1, s1, hn1, hpos1, hk1, hq1, hrun1⟩ := h1 n hn
  obtain ⟨k2, s2, hn2, hk2, hr2, hrun2⟩ := h2 s1 hq1 (n - k1) hn1
  have hsub : n - k1 - k2 = n - (k1 + k2) := by omega
  exact ⟨k1 + k2, s2, hsub ▸ hn2, by omega, by omega, hr2, hrun2.trans hrun1⟩

public theorem safeExec_of_pos {P : Prog} {s : VM.State} {Q : VM.State → Prop}
    (h : SafeExecPos P s Q) : SafeExec P s Q := fun n hn => by
  obtain ⟨k, s', hn', _, hk, hq, hrun⟩ := h n hn
  exact ⟨k, s', hn', hk, hq, hrun⟩

public theorem safeExecPos_step {P : Prog} {s : VM.State} {Q : VM.State → Prop}
    (h : ∀ hs : VM.SafeStep P s, ∃ s', VM.stepSafe P s hs = .next s' ∧ Q s') :
    SafeExecPos P s Q := fun n hn => by
  have hs := VM.SafeHalts.safeStep ⟨n, hn⟩
  obtain ⟨s', hstep, hq⟩ := h hs
  obtain ⟨m, rfl, hm⟩ := safeHaltsIn_step_pred hn hs hstep
  exact ⟨1, s', hm, Nat.zero_lt_one, Nat.le_add_left 1 m, hq,
    runSafeSlow_next_eq ⟨m + 1, hn⟩ ⟨m, hm⟩ hstep⟩

public theorem stepSafe_eq_of_code {P : Prog} {s : VM.State} (hs : VM.SafeStep P s)
    {ins : Instr} (hcode : P.code[s.pc.toNat]'hs.hpc = ins) (hins : VM.InstrSafe P s ins) :
    VM.stepSafe P s hs =
      (VM.stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩
        hs.hmem hs.hhi (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
        ins hins).toStepOut := by
  unfold VM.stepSafe
  revert hins
  rw [← hcode]
  intro _
  rfl

/-! ## 2. Canonical `bn_divmod` Context & Single-Instruction Stepping Helpers -/

public structure CanonCtx (P : Prog) (entry : UInt32) : Prop where
  fit32 : entry.toNat + 85 < 2 ^ 32
  fitCode : entry.toNat + 85 ≤ P.code.size
  codeAt : ∀ i (hi : i < 85),
    P.code[entry.toNat + i]'(by omega) =
      relocInstr entry (bnDivModCanonCode[i]'(bnDivModCanonCode_size ▸ hi))

public theorem canon_pc_toNat {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {off : Nat} (hoff : off < 85) :
    (entry + UInt32.ofNat off).toUSize.toNat = entry.toNat + off := by
  have hfit := ctx.fit32
  rw [UInt32.toNat_toUSize, UInt32.toNat_add, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]

public theorem canon_pc_add1 {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {off : Nat} (hoff : off + 1 < 85) :
    (entry + UInt32.ofNat off).toUSize + 1 = (entry + UInt32.ofNat (off + 1)).toUSize := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hfit := ctx.fit32
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 1 < 2 ^ System.Platform.numBits))
  apply USize.toNat.inj
  rw [USize.toNat_add, canon_pc_toNat ctx (by omega), canon_pc_toNat ctx hoff, h1,
    Nat.mod_eq_of_lt (by
      simpa [USize.size] using
        (by omega : entry.toNat + off + 1 < 2 ^ System.Platform.numBits))]
  omega

private theorem array_get_eq_idx {α : Type} {a : Array α} {i j : Nat} (h : i = j)
    (hi : i < a.size) (hj : j < a.size) : a[i]'hi = a[j]'hj := by subst h; rfl

public theorem canon_code_eq {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) (hs : VM.SafeStep P s) :
    P.code[s.pc.toNat]'hs.hpc =
      relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ hoff)) := by
  have hpn : s.pc.toNat = entry.toNat + off := by rw [hpc]; exact canon_pc_toNat ctx hoff
  exact (array_get_eq_idx hpn hs.hpc (by have := ctx.fitCode; omega)).trans (ctx.codeAt off hoff)

/-- Frame-preserving step: same `hi` and `mem`, jumps to `pc'`, preserves `stk`/`retCount`. -/
public theorem step_branch {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {ins : Instr}
    (hinsEq : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ hoff)) = ins)
    {pc' : USize}
    (heval : ∀ (hs : VM.SafeStep P s) (hiOk : VM.InstrSafe P s ins),
      (VM.stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩
        hs.hmem hs.hhi (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
        ins hiOk).toStepOut = .next ⟨pc', s.hi, s.mem, s.stk, s.retCount⟩) :
    SafeExecPos P s (fun s' => s' = ⟨pc', s.hi, s.mem, s.stk, s.retCount⟩) :=
  safeExecPos_step fun hs => by
    have hc := (canon_code_eq ctx hoff hpc hs).trans hinsEq
    refine ⟨⟨pc', s.hi, s.mem, s.stk, s.retCount⟩, ?_, rfl⟩
    rw [stepSafe_eq_of_code hs hc (hc ▸ hs.hins)]
    exact heval hs (hc ▸ hs.hins)

/-- Register-write step: advances `pc` to `off + 1`, sets `d := v`, preserves `mem`/`stk`/`rc`. -/
public theorem step_set1 {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {ins : Instr}
    (hinsEq : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) = ins)
    {d : Slot} {v : UInt64}
    (heval : ∀ (hs : VM.SafeStep P s) (hiOk : VM.InstrSafe P s ins),
      ∃ hd : Frame.SlotOk s.hi d,
        (VM.stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩
          hs.hmem hs.hhi (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
          ins hiOk).toStepOut =
          .next ⟨s.pc + 1, Frame.set s.hi d v hd hs.hhi, s.mem, s.stk, s.retCount⟩) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧
      s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d then v else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  safeExecPos_step fun hs => by
    have hc := (canon_code_eq ctx (by omega) hpc hs).trans hinsEq
    obtain ⟨hd, hst⟩ := heval hs (hc ▸ hs.hins)
    refine ⟨⟨s.pc + 1, Frame.set s.hi d v hd hs.hhi, s.mem, s.stk, s.retCount⟩, ?_, ?_⟩
    · rw [stepSafe_eq_of_code hs hc (hc ▸ hs.hins)]; exact hst
    · refine ⟨by rw [hpc]; exact canon_pc_add1 ctx hoff, Frame.set_size s.hi d v hd hs.hhi,
        fun u => reg_set_eq hd hs.hhi, rfl, rfl, rfl⟩

/-- `st8` step: advances `pc` to `off + 1`, writes `v` at `addr` in `mem`,
preserves `hi`/`stk`/`rc`. -/
public theorem step_st8 {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {sv sa : Slot}
    (hinsEq : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .st8 sv sa) :
    SafeExecPos P s (fun s' =>
      ∃ (hfit : (reg s.hi sa).toUSize.toNat + 8 ≤ s.mem.size),
        s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧
        s'.hi = s.hi ∧
        s'.mem = s.mem.usetUInt64LE (reg s.hi sa).toUSize (reg s.hi sv) hfit ∧
        s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  safeExecPos_step fun hs => by
    have hc := (canon_code_eq ctx (by omega) hpc hs).trans hinsEq
    have hok : VM.InstrSafe P s (.st8 sv sa) := hc ▸ hs.hins
    have hfit7 := hok.2.2 hs.hhi hok.2.1
    have hva : reg s.hi sa = Frame.get s.hi sa hok.2.1 hs.hhi := reg_eq_get hok.2.1 hs.hhi
    have hvv : reg s.hi sv = Frame.get s.hi sv hok.1 hs.hhi := reg_eq_get hok.1 hs.hhi
    have hfit8 : (reg s.hi sa).toUSize.toNat + 8 ≤ s.mem.size := by rw [hva]; omega
    refine ⟨⟨s.pc + 1, s.hi, st8 s.mem (Frame.get s.hi sa hok.2.1 hs.hhi).toUSize
        (Frame.get s.hi sv hok.1 hs.hhi) hfit7 hs.hmem, s.stk, s.retCount⟩, ?_, ?_⟩
    · rw [stepSafe_eq_of_code hs hc hok]; rfl
    · refine ⟨hfit8, by rw [hpc]; exact canon_pc_add1 ctx hoff, rfl, ?_, rfl, rfl⟩
      unfold st8
      revert hfit8; rw [hva, hvv]; intro _; rfl

/-- `incjlt` step: increments `i` in place and branches to `tgt` if `vi + 1 < vlim`. -/
public theorem step_incjlt {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off tgt : Nat} (hoff : off + 1 < 85) (_htgt : tgt < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {si slim : Slot} (hne : si ≠ slim)
    (hinsEq : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .incjlt si slim (entry + UInt32.ofNat tgt)) :
    SafeExecPos P s (fun s' =>
      let vi := reg s.hi si + 1
      let vlim := reg s.hi slim
      s'.pc = (if vi < vlim then (entry + UInt32.ofNat tgt).toUSize
               else (entry + UInt32.ofNat (off + 1)).toUSize) ∧
      s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = si then vi else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  safeExecPos_step fun hs => by
    have hc := (canon_code_eq ctx (by omega) hpc hs).trans hinsEq
    have hok : VM.InstrSafe P s (.incjlt si slim (entry + UInt32.ofNat tgt)) := hc ▸ hs.hins
    have hvi : reg s.hi si = Frame.get s.hi si hok.1 hs.hhi := reg_eq_get hok.1 hs.hhi
    have hvlim : reg s.hi slim = Frame.get s.hi slim hok.2 hs.hhi := reg_eq_get hok.2 hs.hhi
    let vi := Frame.get s.hi si hok.1 hs.hhi + 1
    let hi' := Frame.set s.hi si vi hok.1 hs.hhi
    have hsz' := Frame.set_size s.hi si vi hok.1 hs.hhi
    have hlim' : Frame.SlotOk hi' slim := by unfold Frame.SlotOk; rw [hsz']; exact hok.2
    have hglim : Frame.get hi' slim hlim' (hsz' ▸ hs.hhi) = Frame.get s.hi slim hok.2 hs.hhi :=
      Frame.get_set_other s.hi si slim vi hne hok.1 hok.2 hs.hhi
    refine ⟨⟨if vi < Frame.get hi' slim hlim' (hsz' ▸ hs.hhi)
        then (entry + UInt32.ofNat tgt).toUSize else s.pc + 1, hi', s.mem, s.stk, s.retCount⟩,
      ?_, ?_⟩
    · rw [stepSafe_eq_of_code hs hc hok]
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
    · refine ⟨?_, hsz', fun u => by rw [hvi]; exact reg_set_eq hok.1 hs.hhi, rfl, rfl, rfl⟩
      dsimp only
      rw [hvi, hvlim, hglim, hpc, canon_pc_add1 ctx hoff]

/-- `subb` step: writes `(diff, borrow')` to `(d0, d1)` (`d0 ≠ d1`) and advances to `off + 1`. -/
public theorem step_subb {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d0 d1 sa sb sc : Slot} (_hne : d0 ≠ d1)
    (hinsEq : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .subb d0 d1 sa sb sc 0xffffffffffffffff) :
    SafeExecPos P s (fun s' =>
      let va := reg s.hi sa
      let vb := reg s.hi sb
      let cin : UInt64 := (decide (reg s.hi sc != 0)).toUInt64
      let diff := va - vb - cin
      let bout : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧
      s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d1 then bout else if u = d0 then diff else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  safeExecPos_step fun hs => by
    have hc := (canon_code_eq ctx (by omega) hpc hs).trans hinsEq
    have hok : VM.InstrSafe P s (.subb d0 d1 sa sb sc 0xffffffffffffffff) := hc ▸ hs.hins
    have hva := reg_eq_get hok.2.2.1 hs.hhi
    have hvb := reg_eq_get hok.2.2.2.1 hs.hhi
    have hvc := reg_eq_get hok.2.2.2.2 hs.hhi
    let va := Frame.get s.hi sa hok.2.2.1 hs.hhi
    let vb := Frame.get s.hi sb hok.2.2.2.1 hs.hhi
    let cin : UInt64 := (decide (Frame.get s.hi sc hok.2.2.2.2 hs.hhi != 0)).toUInt64
    let r0 := (va - vb - cin) &&& 0xffffffffffffffff
    let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    let hi1 := Frame.set s.hi d0 r0 hok.1 hs.hhi
    have hsz1 := Frame.set_size s.hi d0 r0 hok.1 hs.hhi
    have hd1' : Frame.SlotOk hi1 d1 := by unfold Frame.SlotOk; rw [hsz1]; exact hok.2.1
    let hi2 := Frame.set hi1 d1 r1 hd1' (hsz1 ▸ hs.hhi)
    refine ⟨⟨s.pc + 1, hi2, s.mem, s.stk, s.retCount⟩, ?_, ?_⟩
    · rw [stepSafe_eq_of_code hs hc hok]; rfl
    · refine ⟨by rw [hpc]; exact canon_pc_add1 ctx hoff,
        (Frame.set_size hi1 d1 r1 hd1' (hsz1 ▸ hs.hhi)).trans hsz1, fun u => ?_, rfl, rfl, rfl⟩
      dsimp only [hi2, hi1]
      rw [reg_set_eq hd1' (hsz1 ▸ hs.hhi), reg_set_eq hok.1 hs.hhi, hva, hvb, hvc]
      dsimp only [r0, r1, cin, va, vb]
      rw [u64_and_allOnes_eq]

public theorem u64_addr_toUSize {sz : Nat} {base idx : UInt64}
    (hsz : sz < USize.size) (hfit : base.toNat + idx.toNat * 8 + 8 ≤ sz) :
    ((idx <<< 3).toNat = idx.toNat * 8) ∧
    ((base + (idx <<< 3)).toNat = base.toNat + idx.toNat * 8) ∧
    ((base + (idx <<< 3)).toUSize.toNat = base.toNat + idx.toNat * 8) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz' : sz < 2 ^ System.Platform.numBits := hsz
  have hsh : (idx <<< 3).toNat = idx.toNat * 8 := by
    rw [UInt64.toNat_shiftLeft, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  have hadd : (base + (idx <<< 3)).toNat = base.toNat + idx.toNat * 8 := by
    rw [UInt64.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]
  have hus : (base + (idx <<< 3)).toUSize.toNat = base.toNat + idx.toNat * 8 := by
    rw [UInt64.toNat_toUSize, hadd,
      Nat.mod_eq_of_lt (by
        simpa [USize.size] using
          (by omega : base.toNat + idx.toNat * 8 < 2 ^ System.Platform.numBits))]
  exact ⟨hsh, hadd, hus⟩

/-! ## 3. Single-Op Wrappers & Inner Loop Lemmas (`zero`, `shl1`, `cmp`, `subb`) -/

public theorem exec_jeqI {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off tgt : Nat} (hoff : off + 1 < 85) (_htgt : tgt < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {sa : Slot} {imm : UInt64}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .jeqI sa imm (entry + UInt32.ofNat tgt)) :
    SafeExecPos P s (fun s' =>
      s' = ⟨if reg s.hi sa == imm then (entry + UInt32.ofNat tgt).toUSize
            else (entry + UInt32.ofNat (off + 1)).toUSize, s.hi, s.mem, s.stk, s.retCount⟩) :=
  step_branch ctx (by omega) hpc hins fun hs hok => by
    dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
    rw [reg_eq_get hok hs.hhi, hpc, canon_pc_add1 ctx hoff]

public theorem exec_jneI {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off tgt : Nat} (hoff : off + 1 < 85) (_htgt : tgt < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {sa : Slot} {imm : UInt64}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .jneI sa imm (entry + UInt32.ofNat tgt)) :
    SafeExecPos P s (fun s' =>
      s' = ⟨if reg s.hi sa != imm then (entry + UInt32.ofNat tgt).toUSize
            else (entry + UInt32.ofNat (off + 1)).toUSize, s.hi, s.mem, s.stk, s.retCount⟩) :=
  step_branch ctx (by omega) hpc hins fun hs hok => by
    dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
    rw [reg_eq_get hok hs.hhi, hpc, canon_pc_add1 ctx hoff]

public theorem exec_jult {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off tgt : Nat} (hoff : off + 1 < 85) (_htgt : tgt < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {sa sb : Slot}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .jult sa sb (entry + UInt32.ofNat tgt)) :
    SafeExecPos P s (fun s' =>
      s' = ⟨if reg s.hi sa < reg s.hi sb then (entry + UInt32.ofNat tgt).toUSize
            else (entry + UInt32.ofNat (off + 1)).toUSize, s.hi, s.mem, s.stk, s.retCount⟩) :=
  step_branch ctx (by omega) hpc hins fun hs hok => by
    dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
    rw [reg_eq_get hok.1 hs.hhi, reg_eq_get hok.2 hs.hhi, hpc, canon_pc_add1 ctx hoff]

public theorem exec_juge {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off tgt : Nat} (hoff : off + 1 < 85) (_htgt : tgt < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {sa sb : Slot}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .juge sa sb (entry + UInt32.ofNat tgt)) :
    SafeExecPos P s (fun s' =>
      s' = ⟨if reg s.hi sb ≤ reg s.hi sa then (entry + UInt32.ofNat tgt).toUSize
            else (entry + UInt32.ofNat (off + 1)).toUSize, s.hi, s.mem, s.stk, s.retCount⟩) :=
  step_branch ctx (by omega) hpc hins fun hs hok => by
    dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
    rw [reg_eq_get hok.1 hs.hhi, reg_eq_get hok.2 hs.hhi, hpc, canon_pc_add1 ctx hoff]

public theorem exec_jmp {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off tgt : Nat} (hoff : off < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize)
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ hoff)) =
      .jmp (entry + UInt32.ofNat tgt)) :
    SafeExecPos P s (fun s' =>
      s' = ⟨(entry + UInt32.ofNat tgt).toUSize, s.hi, s.mem, s.stk, s.retCount⟩) :=
  step_branch ctx hoff hpc hins fun _ _ => rfl

public theorem exec_movI {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d : Slot} {v : UInt64}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .movI d v) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧ s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d then v else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  step_set1 ctx hoff hpc hins fun _ hok => ⟨hok, rfl⟩

public theorem exec_mov {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d sa : Slot}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .mov d sa) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧ s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d then reg s.hi sa else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  step_set1 ctx hoff hpc hins fun hs hok =>
    ⟨hok.1, by dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]; rw [reg_eq_get hok.2 hs.hhi]⟩

public theorem exec_shlI {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d sa : Slot} {amt : UInt8}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .shlI d sa amt 0xffffffffffffffff) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧ s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d then reg s.hi sa <<< amt.toUInt64 else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  step_set1 ctx hoff hpc hins fun hs hok =>
    ⟨hok.1, by
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
      rw [reg_eq_get hok.2 hs.hhi, u64_and_allOnes_eq]⟩

public theorem exec_lshrI {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d sa : Slot} {amt : UInt8}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .lshrI d sa amt) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧ s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d then reg s.hi sa >>> amt.toUInt64 else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  step_set1 ctx hoff hpc hins fun hs hok =>
    ⟨hok.1, by dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]; rw [reg_eq_get hok.2 hs.hhi]⟩

public theorem exec_andI {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d sa : Slot} {imm : UInt64}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .andI d sa imm) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧ s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d then reg s.hi sa &&& imm else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  step_set1 ctx hoff hpc hins fun hs hok =>
    ⟨hok.1, by dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]; rw [reg_eq_get hok.2 hs.hhi]⟩

public theorem exec_subI {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d sa : Slot} {imm : UInt64}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .subI d sa imm 0xffffffffffffffff) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧ s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d then reg s.hi sa - imm else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  step_set1 ctx hoff hpc hins fun hs hok =>
    ⟨hok.1, by
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
      rw [reg_eq_get hok.2 hs.hhi, u64_and_allOnes_eq]⟩

public theorem exec_addM {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d sa sb : Slot}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .addM d sa sb 0xffffffffffffffff) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧ s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d then reg s.hi sa + reg s.hi sb else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  step_set1 ctx hoff hpc hins fun hs hok =>
    ⟨hok.1, by
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
      rw [reg_eq_get hok.2.1 hs.hhi, reg_eq_get hok.2.2 hs.hhi, u64_and_allOnes_eq]⟩

public theorem exec_or {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d sa sb : Slot}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .or d sa sb) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧ s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d then reg s.hi sa ||| reg s.hi sb else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  step_set1 ctx hoff hpc hins fun hs hok =>
    ⟨hok.1, by
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
      rw [reg_eq_get hok.2.1 hs.hhi, reg_eq_get hok.2.2 hs.hhi]⟩

public theorem exec_lshr {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d sa sb : Slot}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .lshr d sa sb 64) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧ s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d then reg s.hi sa >>> (reg s.hi sb % 64) else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  step_set1 ctx hoff hpc hins fun hs hok =>
    ⟨hok.1, by
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
      rw [reg_eq_get hok.2.1 hs.hhi, reg_eq_get hok.2.2 hs.hhi]; rfl⟩

public theorem exec_shlM {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d sa sb : Slot}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .shlM d sa sb 64 0xffffffffffffffff) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧ s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u = if u = d then reg s.hi sa <<< (reg s.hi sb % 64) else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  step_set1 ctx hoff hpc hins fun hs hok =>
    ⟨hok.1, by
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
      rw [reg_eq_get hok.2.1 hs.hhi, reg_eq_get hok.2.2 hs.hhi, u64_and_allOnes_eq]; rfl⟩

public theorem exec_ld8 {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {s : VM.State} {off : Nat} (hoff : off + 1 < 85)
    (hpc : s.pc = (entry + UInt32.ofNat off).toUSize) {d sa : Slot}
    (hins : relocInstr entry (bnDivModCanonCode[off]'(bnDivModCanonCode_size ▸ (by omega))) =
      .ld8 d sa 0xffffffffffffffff) :
    SafeExecPos P s (fun s' =>
      s'.pc = (entry + UInt32.ofNat (off + 1)).toUSize ∧ s'.hi.size = s.hi.size ∧
      (∀ u, reg s'.hi u =
        if u = d then UInt64.ofNat (limbAt s.mem (reg s.hi sa).toUSize.toNat)
        else reg s.hi u) ∧
      s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount) :=
  step_set1 ctx hoff hpc hins fun hs hok =>
    ⟨hok.1, by
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]
      have hfit := hok.2.2 hs.hhi hok.2.1
      have hva := reg_eq_get hok.2.1 hs.hhi
      rw [u64_and_allOnes_eq, hva]
      have hld := limbAt_eq_ld8 hfit hs.hmem
      have hof : UInt64.ofNat
          (ld8 s.mem (Frame.get s.hi sa hok.2.1 hs.hhi).toUSize hfit hs.hmem).toNat =
          ld8 s.mem (Frame.get s.hi sa hok.2.1 hs.hhi).toUSize hfit hs.hmem := UInt64.ofNat_toNat
      rw [hld, hof]⟩

/-- Shared memory-frame invariant: `mem` has same size as `mem0` and agrees outside `q ∪ r`. -/
@[expose] public def MemOutAgree (mem0 mem : ByteArray) (q na r nb : UInt64) : Prop :=
  ∃ hsz : mem.size = mem0.size,
    ∀ j (hj : j < mem0.size),
      (j < q.toNat ∨ q.toNat + na.toNat * 8 ≤ j) →
      (j < r.toNat ∨ r.toNat + nb.toNat * 8 ≤ j) →
      mem[j]'(hsz ▸ hj) = mem0[j]'hj

public theorem memOutAgree_uset {mem0 mem : ByteArray} {q na r nb : UInt64}
    (hag : MemOutAgree mem0 mem q na r nb) {off : USize} {v : UInt64}
    (hfit : off.toNat + 8 ≤ mem.size)
    (hin : (q.toNat ≤ off.toNat ∧ off.toNat + 8 ≤ q.toNat + na.toNat * 8) ∨
           (r.toNat ≤ off.toNat ∧ off.toNat + 8 ≤ r.toNat + nb.toNat * 8)) :
    MemOutAgree mem0 (mem.usetUInt64LE off v hfit) q na r nb := by
  have hsz := ByteArray.size_usetUInt64LE mem off v hfit
  refine ⟨hsz.trans hag.1, fun j hj hdq hdr => ?_⟩
  rw [ByteArray.getElem_usetUInt64LE]
  have hnot : ¬(off.toNat ≤ j ∧ j < off.toNat + 8) := by
    rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hdq with hlt | hge <;> omega
    · rcases hdr with hlt | hge <;> omega
  simp only [hnot, ↓reduceIte]
  exact hag.2 j hj hdq hdr

/-- Zero-loop `[13..17]` (for `q`) or `[20..24]` (for `r`). -/
public theorem bnDiv_zeroLoop {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {offBase : Nat} (hoffB : offBase + 5 < 85) {sBase sLim : Slot}
    (h0 : relocInstr entry (bnDivModCanonCode[offBase]'(bnDivModCanonCode_size ▸ (by omega))) =
      .shlI 9 8 3 0xffffffffffffffff)
    (h1 : relocInstr entry (bnDivModCanonCode[offBase + 1]'(bnDivModCanonCode_size ▸ (by omega))) =
      .addM 9 sBase 9 0xffffffffffffffff)
    (h2 : relocInstr entry (bnDivModCanonCode[offBase + 2]'(bnDivModCanonCode_size ▸ (by omega))) =
      .movI 7 0)
    (h3 : relocInstr entry (bnDivModCanonCode[offBase + 3]'(bnDivModCanonCode_size ▸ (by omega))) =
      .st8 7 9)
    (h4 : relocInstr entry (bnDivModCanonCode[offBase + 4]'(bnDivModCanonCode_size ▸ (by omega))) =
      .incjlt 8 sLim (entry + UInt32.ofNat offBase))
    (hsBase : sBase ≠ 7 ∧ sBase ≠ 8 ∧ sBase ≠ 9)
    (hsLim : sLim ≠ 7 ∧ sLim ≠ 8 ∧ sLim ≠ 9)
    {base lim : UInt64} {mem0 : ByteArray} (hsz : mem0.size < USize.size)
    (hfit : base.toNat + lim.toNat * 8 ≤ mem0.size) :
    ∀ (rem : Nat) (s : VM.State),
      s.pc = (entry + UInt32.ofNat offBase).toUSize →
      (hmsz : s.mem.size = mem0.size) →
      reg s.hi sBase = base →
      reg s.hi sLim = lim →
      (reg s.hi 8).toNat + rem = lim.toNat →
      0 < rem →
      SafeExec P s (fun s' =>
        s'.pc = (entry + UInt32.ofNat (offBase + 5)).toUSize ∧
        s'.hi.size = s.hi.size ∧
        (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → reg s'.hi u = reg s.hi u) ∧
        ∃ (hsz' : s'.mem.size = mem0.size),
          limbsNat s'.mem (base.toNat + (reg s.hi 8).toNat * 8) rem = 0 ∧
          (∀ j (hj : j < mem0.size),
            (j < base.toNat + (reg s.hi 8).toNat * 8 ∨ base.toNat + lim.toNat * 8 ≤ j) →
            s'.mem[j]'(hsz' ▸ hj) = s.mem[j]'(hmsz ▸ hj)) ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount)
  | 0, _, _, _, _, _, _, hpos => by omega
  | rem + 1, s, hpc, hmsz, hBase, hLim, hsum, _ => by
    let idx := reg s.hi 8
    have hidx_eq : reg s.hi 8 = idx := rfl
    rw [hidx_eq] at hsum ⊢
    have hidxLt : idx.toNat < lim.toNat := by omega
    have haddr := u64_addr_toUSize hsz (base := base) (idx := idx) (by omega)
    refine safeExec_bind (safeExec_of_pos (exec_shlI ctx (by omega) hpc h0)) fun s1 hs1 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_addM ctx (by omega) hs1.1 h1)) fun s2 hs2 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_movI ctx (by omega) hs2.1 h2)) fun s3 hs3 => ?_
    refine safeExec_bind (safeExec_of_pos (step_st8 ctx (by omega) hs3.1 h3)) fun s4 hs4 => ?_
    obtain ⟨hfit4, hpc4, hhi4, hmem4, hstk4, hrc4⟩ := hs4
    refine safeExec_bind (safeExec_of_pos (step_incjlt ctx (by omega) (by omega) hpc4
      (by intro h; exact hsLim.2.1 h.symm) h4)) fun s5 hs5 => ?_
    have hreg3_9 : reg s3.hi 9 = base + (idx <<< 3) := by
      rw [hs3.2.2.1 9, ite_f (by decide),
        hs2.2.2.1 9, ite_t rfl, hs1.2.2.1 sBase, ite_f hsBase.2.2,
        hs1.2.2.1 9, ite_t rfl, hBase]; rfl
    have hreg3_7 : reg s3.hi 7 = 0 := by rw [hs3.2.2.1 7, ite_t rfl]
    have hreg3_8 : reg s3.hi 8 = idx := by
      rw [hs3.2.2.1 8, ite_f (by decide), hs2.2.2.1 8, ite_f (by decide),
        hs1.2.2.1 8, ite_f (by decide)]
    have hreg3_lim : reg s3.hi sLim = lim := by
      rw [hs3.2.2.1 sLim, ite_f hsLim.1, hs2.2.2.1 sLim, ite_f hsLim.2.2,
        hs1.2.2.1 sLim, ite_f hsLim.2.2, hLim]
    have hreg3_base : reg s3.hi sBase = base := by
      rw [hs3.2.2.1 sBase, ite_f hsBase.1, hs2.2.2.1 sBase, ite_f hsBase.2.2,
        hs1.2.2.1 sBase, ite_f hsBase.2.2, hBase]
    have hreg4_8 : reg s4.hi 8 = idx := hhi4 ▸ hreg3_8
    have hreg4_lim : reg s4.hi sLim = lim := hhi4 ▸ hreg3_lim
    have hidx1 : (idx + 1).toNat = idx.toNat + 1 := by
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hmsz5 : s5.mem.size = mem0.size := by
      rw [hs5.2.2.2.1, hmem4, ByteArray.size_usetUInt64LE, hs3.2.2.2.1, hs2.2.2.2.1,
        hs1.2.2.2.1, hmsz]
    have hpresU : ∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → reg s5.hi u = reg s.hi u := by
      intro u h7 h8 h9
      rw [hs5.2.2.1 u, ite_f h8, hhi4, hs3.2.2.1 u, ite_f h7, hs2.2.2.1 u, ite_f h9,
        hs1.2.2.1 u, ite_f h9]
    have hfitZ : (base + (idx <<< 3)).toUSize.toNat + 8 ≤ s.mem.size := by
      rw [hmsz, haddr.2.2]; omega
    have hmem5_eq : s5.mem = s.mem.usetUInt64LE (base + (idx <<< 3)).toUSize 0 hfitZ := by
      rw [hs5.2.2.2.1, hmem4]
      exact usetUInt64LE_congr
        (hs3.2.2.2.1.trans (hs2.2.2.2.1.trans hs1.2.2.2.1))
        (congrArg UInt64.toUSize hreg3_9) hreg3_7
    have hlimb0 : limbAt s5.mem (base.toNat + idx.toNat * 8) = 0 := by
      rw [hmem5_eq, ← haddr.2.2, limbAt_uset_self _ (hmsz ▸ hsz)]; rfl
    have hdisj5 : ∀ j (hj : j < mem0.size),
        (j < base.toNat + idx.toNat * 8 ∨ base.toNat + (idx.toNat + 1) * 8 ≤ j) →
        s5.mem[j]'(hmsz5 ▸ hj) = s.mem[j]'(hmsz ▸ hj) := by
      intro j hj hd
      have hj' : j < (s.mem.usetUInt64LE (base + (idx <<< 3)).toUSize 0 hfitZ).size := by
        rw [ByteArray.size_usetUInt64LE, hmsz]; exact hj
      rw [getElem_eq_of_eq hmem5_eq (hmsz5 ▸ hj) hj', ByteArray.getElem_usetUInt64LE]
      have hnot : ¬((base + (idx <<< 3)).toUSize.toNat ≤ j ∧
          j < (base + (idx <<< 3)).toUSize.toNat + 8) := by rw [haddr.2.2]; omega
      rw [ite_f hnot]
    cases rem with
    | zero =>
      have hnotlt : ¬(idx + 1 < lim) := by
        rw [UInt64.lt_iff_toNat_lt, hidx1]; omega
      refine safeExec_refl ?_
      have hpc5 : s5.pc = (entry + UInt32.ofNat (offBase + 5)).toUSize := by
        have h := hs5.1
        rw [hreg4_8, hreg4_lim, ite_f hnotlt] at h; exact h
      refine ⟨hpc5, hs5.2.1.trans (hhi4 ▸ hs3.2.1.trans (hs2.2.1.trans hs1.2.1)), hpresU,
        hmsz5, ?_, fun j hj hd => hdisj5 j hj (by rcases hd with hlt | hge <;> omega),
        hs5.2.2.2.2.1.trans (hstk4.trans (hs3.2.2.2.2.1.trans (hs2.2.2.2.2.1.trans hs1.2.2.2.2.1))),
        hs5.2.2.2.2.2.trans (hrc4.trans (hs3.2.2.2.2.2.trans (hs2.2.2.2.2.2.trans hs1.2.2.2.2.2)))⟩
      simp only [limbsNat, Nat.zero_mul, Nat.add_zero]
      exact hlimb0
    | succ rem' =>
      have hlt5 : idx + 1 < lim := UInt64.lt_iff_toNat_lt.mpr (by rw [hidx1]; omega)
      have hpc5 : s5.pc = (entry + UInt32.ofNat offBase).toUSize := by
        have h := hs5.1
        rw [hreg4_8, hreg4_lim, ite_t hlt5] at h; exact h
      have hreg5_8 : reg s5.hi 8 = idx + 1 := by rw [hs5.2.2.1 8, ite_t rfl, hreg4_8]
      refine safeExec_bind (bnDiv_zeroLoop ctx hoffB h0 h1 h2 h3 h4 hsBase hsLim hsz hfit
        (rem' + 1) s5 hpc5 hmsz5 (by rw [hpresU sBase hsBase.1 hsBase.2.1 hsBase.2.2, hBase])
        (by rw [hpresU sLim hsLim.1 hsLim.2.1 hsLim.2.2, hLim]) (by rw [hreg5_8, hidx1]; omega)
        (by omega)) fun s6 hs6 => safeExec_refl ?_
      have hsz6 := hs6.2.2.2.1
      have hlimb0_6 : limbAt s6.mem (base.toNat + idx.toNat * 8) = 0 := by
        have hcon : limbAt s6.mem (base.toNat + idx.toNat * 8) =
            limbAt s5.mem (base.toNat + idx.toNat * 8) := by
          apply limbAt_congr (hsz6.trans hmsz5.symm) (by rw [hsz6]; omega) (hsz6 ▸ hsz)
          intro j hj1 hj2
          exact hs6.2.2.2.2.2.1 j (by omega) (Or.inl (by rw [hreg5_8, hidx1]; omega))
        exact hcon.trans hlimb0
      refine ⟨hs6.1, hs6.2.1.trans (hs5.2.1.trans (hhi4 ▸ hs3.2.1.trans (hs2.2.1.trans hs1.2.1))),
        fun u h7 h8 h9 => (hs6.2.2.1 u h7 h8 h9).trans (hpresU u h7 h8 h9),
        hsz6, ?_, fun j hj hd => ?_,
        hs6.2.2.2.2.2.2.1.trans (hs5.2.2.2.2.1.trans (hstk4.trans
          (hs3.2.2.2.2.1.trans (hs2.2.2.2.2.1.trans hs1.2.2.2.2.1)))),
        hs6.2.2.2.2.2.2.2.trans (hs5.2.2.2.2.2.trans (hrc4.trans
          (hs3.2.2.2.2.2.trans (hs2.2.2.2.2.2.trans hs1.2.2.2.2.2))))⟩
      · rw [limbsNat_step _ _ (rem' + 1), hlimb0_6, Nat.zero_add]
        have hrest := hs6.2.2.2.2.1
        rw [hreg5_8, hidx1, show base.toNat + (idx.toNat + 1) * 8 = base.toNat + idx.toNat * 8 + 8
          by omega] at hrest
        rw [hrest]
      · exact (hs6.2.2.2.2.2.1 j hj
          (by rw [hreg5_8, hidx1]; rcases hd with hlt | hge <;> omega)).trans
          (hdisj5 j hj (by rcases hd with hlt | hge <;> omega))

public theorem u64_shl1_or_bit {x bit : UInt64} (hbit : bit.toNat ≤ 1) :
    ((x <<< 1) ||| bit).toNat + (x >>> 63).toNat * 2 ^ 64 = 2 * x.toNat + bit.toNat ∧
    (x >>> 63).toNat ≤ 1 := by
  have hx := x.toNat_lt
  have hshl : (x <<< 1).toNat = (x.toNat * 2) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq]
  have hshr : (x >>> 63).toNat = x.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 from rfl,
      Nat.shiftRight_eq_div_pow]
  have hbitEq : ((x <<< 1) ||| bit).toNat = (x <<< 1).toNat + bit.toNat := by
    rw [UInt64.toNat_or, hshl]
    have hev : (x.toNat * 2) % 2 ^ 64 = ((x.toNat * 2) % 2 ^ 64 / 2) * 2 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit with h0 | h1
    · simp [h0]
    · rw [h1, hev, show 2 = 2 ^ 1 from rfl, Nat.or_comm, Nat.add_comm]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
        have h10 : (1 : Nat).testBit (j + 1) = false := by
          rw [Nat.testBit_lt_two_pow
            (by have : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (by omega) 2; omega)]
        rw [h10, Bool.false_or]
        have hsum : (1 + ((x.toNat * 2) % 2 ^ 64 / 2) * 2) / 2 =
            (x.toNat * 2) % 2 ^ 64 / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hsum, Nat.mul_div_cancel _ (by decide)]
  rw [hbitEq, hshl, hshr]
  omega

/-- Shift-left loop `[38..45]`: shifts `r[j..nb-1]` left by 1 with carry-in `reg s.hi 9 ≤ 1`. -/
public theorem bnDiv_shl1Loop {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {r nb : UInt64} {mem0 : ByteArray} (hsz : mem0.size < USize.size)
    (hfit : r.toNat + nb.toNat * 8 ≤ mem0.size) :
    ∀ (rem : Nat) (s : VM.State),
      s.pc = (entry + UInt32.ofNat 38).toUSize →
      (hmsz : s.mem.size = mem0.size) →
      reg s.hi 5 = r →
      reg s.hi 3 = nb →
      (reg s.hi 9).toNat ≤ 1 →
      (reg s.hi 10).toNat + rem = nb.toNat →
      0 < rem →
      SafeExec P s (fun s' =>
        s'.pc = (entry + UInt32.ofNat 46).toUSize ∧
        s'.hi.size = s.hi.size ∧
        (∀ u, u ≠ 9 → u ≠ 10 → u ≠ 12 → u ≠ 13 → u ≠ 14 → reg s'.hi u = reg s.hi u) ∧
        (reg s'.hi 9).toNat ≤ 1 ∧
        ∃ (hsz' : s'.mem.size = mem0.size),
          limbsNat s'.mem (r.toNat + (reg s.hi 10).toNat * 8) rem +
              (reg s'.hi 9).toNat * 2 ^ (64 * rem) =
            2 * limbsNat s.mem (r.toNat + (reg s.hi 10).toNat * 8) rem + (reg s.hi 9).toNat ∧
          (∀ j (hj : j < mem0.size),
            (j < r.toNat + (reg s.hi 10).toNat * 8 ∨ r.toNat + nb.toNat * 8 ≤ j) →
            s'.mem[j]'(hsz' ▸ hj) = s.mem[j]'(hmsz ▸ hj)) ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount)
  | 0, _, _, _, _, _, _, _, hpos => by omega
  | rem + 1, s, hpc, hmsz, hR, hNb, hcLe, hsum, _ => by
    let idx := reg s.hi 10
    let cin := reg s.hi 9
    have hidx_eq : reg s.hi 10 = idx := rfl
    have hcin_eq : reg s.hi 9 = cin := rfl
    rw [hidx_eq] at hsum ⊢
    rw [hcin_eq] at hcLe ⊢
    have hidxLt : idx.toNat < nb.toNat := by omega
    have haddr := u64_addr_toUSize hsz (base := r) (idx := idx) (by omega)
    refine safeExec_bind (safeExec_of_pos (exec_shlI ctx (by decide) hpc rfl)) fun s1 hs1 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_addM ctx (by decide) hs1.1 rfl)) fun s2 hs2 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_ld8 ctx (by decide) hs2.1 rfl)) fun s3 hs3 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_shlI ctx (by decide) hs3.1 rfl)) fun s4 hs4 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_or ctx (by decide) hs4.1 rfl)) fun s5 hs5 => ?_
    refine safeExec_bind (safeExec_of_pos (step_st8 ctx (by decide) hs5.1 rfl)) fun s6 hs6 => ?_
    obtain ⟨hfit6, hpc6, hhi6, hmem6, hstk6, hrc6⟩ := hs6
    refine safeExec_bind (safeExec_of_pos (exec_lshrI ctx (by decide) hpc6 rfl)) fun s7 hs7 => ?_
    refine safeExec_bind (safeExec_of_pos (step_incjlt ctx (by decide) (by decide) hs7.1
      (by decide) rfl)) fun s8 hs8 => ?_
    have hm5 : s5.mem = s.mem :=
      hs5.2.2.2.1.trans (hs4.2.2.2.1.trans (hs3.2.2.2.1.trans (hs2.2.2.2.1.trans hs1.2.2.2.1)))
    have hr12_2 : reg s2.hi 12 = r + (idx <<< 3) := by
      rw [hs2.2.2.1 12, ite_t rfl, hs1.2.2.1 5, ite_f (by decide), hs1.2.2.1 12, ite_t rfl, hR]; rfl
    let limb : UInt64 := UInt64.ofNat (limbAt s.mem (r.toNat + idx.toNat * 8))
    have hlimb_toNat : limb.toNat = limbAt s.mem (r.toNat + idx.toNat * 8) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (limbAt_lt ..)]
    have hr13_3 : reg s3.hi 13 = limb := by
      rw [hs3.2.2.1 13, ite_t rfl, hr12_2, haddr.2.2, hs2.2.2.2.1, hs1.2.2.2.1]
    have hr14_4 : reg s4.hi 14 = limb <<< 1 := by
      rw [hs4.2.2.1 14, ite_t rfl, hs3.2.2.1 13, ite_t rfl, hr12_2, haddr.2.2,
        hs2.2.2.2.1, hs1.2.2.2.1]; rfl
    have hr9_5 : reg s5.hi 9 = (limb <<< 1) ||| cin := by
      rw [hs5.2.2.1 9, ite_t rfl, hr14_4, hs4.2.2.1 9, ite_f (by decide),
        hs3.2.2.1 9, ite_f (by decide), hs2.2.2.1 9, ite_f (by decide),
        hs1.2.2.1 9, ite_f (by decide)]
    have hr12_5 : reg s5.hi 12 = r + (idx <<< 3) := by
      rw [hs5.2.2.1 12, ite_f (by decide), hs4.2.2.1 12, ite_f (by decide),
        hs3.2.2.1 12, ite_f (by decide), hr12_2]
    have hr13_6 : reg s6.hi 13 = limb := by
      rw [hhi6, hs5.2.2.1 13, ite_f (by decide), hs4.2.2.1 13, ite_f (by decide), hr13_3]
    have hr9_7 : reg s7.hi 9 = limb >>> 63 := by
      rw [hs7.2.2.1 9, ite_t rfl, hr13_6]; rfl
    have hr10_7 : reg s7.hi 10 = idx := by
      rw [hs7.2.2.1 10, ite_f (by decide), hhi6, hs5.2.2.1 10, ite_f (by decide),
        hs4.2.2.1 10, ite_f (by decide), hs3.2.2.1 10, ite_f (by decide),
        hs2.2.2.1 10, ite_f (by decide), hs1.2.2.1 10, ite_f (by decide)]
    have hpresU : ∀ u, u ≠ 9 → u ≠ 10 → u ≠ 12 → u ≠ 13 → u ≠ 14 → reg s8.hi u = reg s.hi u := by
      intro u h9 h10 h12 h13 h14
      rw [hs8.2.2.1 u, ite_f h10, hs7.2.2.1 u, ite_f h9, hhi6,
        hs5.2.2.1 u, ite_f h9, hs4.2.2.1 u, ite_f h14, hs3.2.2.1 u, ite_f h13,
        hs2.2.2.1 u, ite_f h12, hs1.2.2.1 u, ite_f h12]
    have hr3_7 : reg s7.hi 3 = nb := by
      rw [hs7.2.2.1 3, ite_f (by decide), hhi6, hs5.2.2.1 3, ite_f (by decide),
        hs4.2.2.1 3, ite_f (by decide), hs3.2.2.1 3, ite_f (by decide),
        hs2.2.2.1 3, ite_f (by decide), hs1.2.2.1 3, ite_f (by decide), hNb]
    have hmsz8 : s8.mem.size = mem0.size := by
      rw [hs8.2.2.2.1, hs7.2.2.2.1, hmem6, ByteArray.size_usetUInt64LE, hm5, hmsz]
    have hfitS : (r + (idx <<< 3)).toUSize.toNat + 8 ≤ s.mem.size := by
      rw [hmsz, haddr.2.2]; omega
    have hmem8_eq : s8.mem = s.mem.usetUInt64LE (r + (idx <<< 3)).toUSize ((limb <<< 1) ||| cin)
        hfitS := by
      rw [hs8.2.2.2.1, hs7.2.2.2.1, hmem6]
      exact usetUInt64LE_congr hm5 (congrArg UInt64.toUSize hr12_5) hr9_5
    have hlimbNew : limbAt s8.mem (r.toNat + idx.toNat * 8) = ((limb <<< 1) ||| cin).toNat := by
      rw [hmem8_eq, ← haddr.2.2, limbAt_uset_self _ (hmsz ▸ hsz)]
    have hdisj8 : ∀ j (hj : j < mem0.size),
        (j < r.toNat + idx.toNat * 8 ∨ r.toNat + (idx.toNat + 1) * 8 ≤ j) →
        s8.mem[j]'(hmsz8 ▸ hj) = s.mem[j]'(hmsz ▸ hj) := by
      intro j hj hd
      have hj' : j < (s.mem.usetUInt64LE (r + (idx <<< 3)).toUSize
          ((limb <<< 1) ||| cin) hfitS).size := by
        rw [ByteArray.size_usetUInt64LE, hmsz]; exact hj
      rw [getElem_eq_of_eq hmem8_eq (hmsz8 ▸ hj) hj', ByteArray.getElem_usetUInt64LE]
      have hnot : ¬((r + (idx <<< 3)).toUSize.toNat ≤ j ∧
          j < (r + (idx <<< 3)).toUSize.toNat + 8) := by rw [haddr.2.2]; omega
      rw [ite_f hnot]
    have hbitArith := u64_shl1_or_bit (x := limb) (bit := cin) hcLe
    have hidx1 : (idx + 1).toNat = idx.toNat + 1 := by
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hr9_8 : reg s8.hi 9 = limb >>> 63 := by rw [hs8.2.2.1 9, ite_f (by decide), hr9_7]
    have hr10_8 : reg s8.hi 10 = idx + 1 := by rw [hs8.2.2.1 10, ite_t rfl, hr10_7]
    have hhiSz8 : s8.hi.size = s.hi.size :=
      hs8.2.1.trans (hs7.2.1.trans (hhi6 ▸ hs5.2.1.trans (hs4.2.1.trans
        (hs3.2.1.trans (hs2.2.1.trans hs1.2.1)))))
    have hstk8 : s8.stk = s.stk :=
      hs8.2.2.2.2.1.trans (hs7.2.2.2.2.1.trans (hstk6.trans (hs5.2.2.2.2.1.trans
        (hs4.2.2.2.2.1.trans (hs3.2.2.2.2.1.trans (hs2.2.2.2.2.1.trans hs1.2.2.2.2.1))))))
    have hrc8 : s8.retCount = s.retCount :=
      hs8.2.2.2.2.2.trans (hs7.2.2.2.2.2.trans (hrc6.trans (hs5.2.2.2.2.2.trans
        (hs4.2.2.2.2.2.trans (hs3.2.2.2.2.2.trans (hs2.2.2.2.2.2.trans hs1.2.2.2.2.2))))))
    cases rem with
    | zero =>
      have hnotlt : ¬(idx + 1 < nb) := by rw [UInt64.lt_iff_toNat_lt, hidx1]; omega
      have hpc8 : s8.pc = (entry + UInt32.ofNat 46).toUSize := by
        have h := hs8.1
        rw [hr10_7, hr3_7, ite_f hnotlt] at h; exact h
      refine safeExec_refl ⟨hpc8, hhiSz8, hpresU, by rw [hr9_8]; exact hbitArith.2, hmsz8, ?_,
        fun j hj hd => hdisj8 j hj (by rcases hd with hlt | hge <;> omega), hstk8, hrc8⟩
      simp only [limbsNat, Nat.zero_mul, Nat.add_zero]
      rw [hlimbNew, hr9_8, ← hlimb_toNat]
      exact hbitArith.1
    | succ rem' =>
      have hlt8 : idx + 1 < nb := UInt64.lt_iff_toNat_lt.mpr (by rw [hidx1]; omega)
      have hpc8 : s8.pc = (entry + UInt32.ofNat 38).toUSize := by
        have h := hs8.1
        rw [hr10_7, hr3_7, ite_t hlt8] at h; exact h
      refine safeExec_bind (bnDiv_shl1Loop ctx hsz hfit (rem' + 1) s8 hpc8 hmsz8
        (by rw [hpresU 5 (by decide) (by decide) (by decide) (by decide) (by decide), hR])
        (by rw [hpresU 3 (by decide) (by decide) (by decide) (by decide) (by decide), hNb])
        (by rw [hr9_8]; exact hbitArith.2) (by rw [hr10_8, hidx1]; omega) (by omega))
        fun s9 hs9 => safeExec_refl ?_
      have hsz9 := hs9.2.2.2.2.1
      have hlimb0_9 : limbAt s9.mem (r.toNat + idx.toNat * 8) = ((limb <<< 1) ||| cin).toNat := by
        have hcon : limbAt s9.mem (r.toNat + idx.toNat * 8) =
            limbAt s8.mem (r.toNat + idx.toNat * 8) := by
          apply limbAt_congr (hsz9.trans hmsz8.symm) (by rw [hsz9]; omega) (hsz9 ▸ hsz)
          intro j hj1 hj2
          exact hs9.2.2.2.2.2.2.1 j (by omega) (Or.inl (by rw [hr10_8, hidx1]; omega))
        exact hcon.trans hlimbNew
      have htailOld : limbsNat s8.mem (r.toNat + idx.toNat * 8 + 8) (rem' + 1) =
          limbsNat s.mem (r.toNat + idx.toNat * 8 + 8) (rem' + 1) := by
        apply limbsNat_congr (hmsz8.trans hmsz.symm) (by rw [hmsz8]; omega) (hmsz8 ▸ hsz)
        intro j hj1 hj2
        exact hdisj8 j (by omega) (Or.inr (by omega))
      refine ⟨hs9.1, hs9.2.1.trans hhiSz8,
        fun u h9 h10 h12 h13 h14 => (hs9.2.2.1 u h9 h10 h12 h13 h14).trans
          (hpresU u h9 h10 h12 h13 h14),
        hs9.2.2.2.1, hsz9, ?_,
        fun j hj hd => (hs9.2.2.2.2.2.2.1 j hj
          (by rw [hr10_8, hidx1]; rcases hd with hlt | hge <;> omega)).trans
          (hdisj8 j hj (by rcases hd with hlt | hge <;> omega)),
        hs9.2.2.2.2.2.2.2.1.trans hstk8, hs9.2.2.2.2.2.2.2.2.trans hrc8⟩
      have hrec := hs9.2.2.2.2.2.1
      rw [hr10_8, hidx1, hr9_8,
        show r.toNat + (idx.toNat + 1) * 8 = r.toNat + idx.toNat * 8 + 8 by omega,
        htailOld] at hrec
      rw [limbsNat_step _ _ (rem' + 1), limbsNat_step _ _ (rem' + 1), hlimb0_9]
      rw [show 64 * (rem' + 1 + 1) = 64 * (rem' + 1) + 64 by omega, Nat.pow_add, ← Nat.mul_assoc]
      have hmul : (limbsNat s9.mem (r.toNat + idx.toNat * 8 + 8) (rem' + 1) +
            (reg s9.hi 9).toNat * 2 ^ (64 * (rem' + 1))) * 2 ^ 64 =
          (2 * limbsNat s.mem (r.toNat + idx.toNat * 8 + 8) (rem' + 1) + (limb >>> 63).toNat) *
            2 ^ 64 := congrArg (· * 2 ^ 64) hrec
      rw [Nat.add_mul, Nat.add_mul] at hmul
      have hba := hbitArith.1
      rw [hlimb_toNat] at hba
      omega

/-- Compare loop `[48..56]`: compares `r[0..j-1]` vs `b[0..j-1]` from MSB `j - 1` down to `0`,
landing at `57` iff `limbsNat r j ≥ limbsNat b j`, else `66` (leaving `mem` unchanged). -/
public theorem bnDiv_cmpLoop {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {b r nb : UInt64} {mem0 : ByteArray} (hsz : mem0.size < USize.size)
    (hbFit : b.toNat + nb.toNat * 8 ≤ mem0.size) (hrFit : r.toNat + nb.toNat * 8 ≤ mem0.size) :
    ∀ (j : Nat) (s : VM.State),
      j ≤ nb.toNat →
      s.pc = (entry + UInt32.ofNat 48).toUSize →
      s.mem.size = mem0.size →
      reg s.hi 2 = b →
      reg s.hi 5 = r →
      (reg s.hi 9).toNat = j →
      SafeExec P s (fun s' =>
        s'.pc = (if limbsNat s.mem r.toNat j < limbsNat s.mem b.toNat j
                 then (entry + UInt32.ofNat 66).toUSize
                 else (entry + UInt32.ofNat 57).toUSize) ∧
        s'.hi.size = s.hi.size ∧
        (∀ u, u ≠ 9 → u ≠ 10 → u ≠ 12 → reg s'.hi u = reg s.hi u) ∧
        s'.mem = s.mem ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount)
  | 0, s, _, hpc, _, _, _, h9 => by
    refine safeExec_bind (safeExec_of_pos (exec_jeqI ctx (by decide) (by decide) hpc rfl))
      fun s1 hs1 => safeExec_refl ?_
    have h9_0 : reg s.hi 9 = 0 := UInt64.toNat.inj h9
    subst hs1
    simp [h9_0, limbsNat]
  | j + 1, s, hjLe, hpc, hmsz, hB, hR, h9 => by
    have h9Ne : (reg s.hi 9 == 0) = false := beq_false_of_ne (fun h => by rw [h] at h9; cases h9)
    have hj1 : (reg s.hi 9 - 1).toNat = j := by
      have h1 : (1 : UInt64) ≤ reg s.hi 9 :=
        UInt64.le_iff_toNat_le.mpr (by rw [h9]; change 1 ≤ j + 1; omega)
      rw [UInt64.toNat_sub_of_le _ _ h1, h9]; rfl
    let jU := reg s.hi 9 - 1
    have haddrR := u64_addr_toUSize hsz (base := r) (idx := jU) (by rw [hj1]; omega)
    have haddrB := u64_addr_toUSize hsz (base := b) (idx := jU) (by rw [hj1]; omega)
    refine safeExec_bind (safeExec_of_pos (exec_jeqI ctx (by decide) (by decide) hpc rfl))
      fun s1 hs1 => ?_
    have hpc1 : s1.pc = (entry + UInt32.ofNat 49).toUSize := by rw [hs1]; simp [h9Ne]
    refine safeExec_bind (safeExec_of_pos (exec_subI ctx (by decide) hpc1 rfl)) fun s2 hs2 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_shlI ctx (by decide) hs2.1 rfl)) fun s3 hs3 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_addM ctx (by decide) hs3.1 rfl)) fun s4 hs4 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_ld8 ctx (by decide) hs4.1 rfl)) fun s5 hs5 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_addM ctx (by decide) hs5.1 rfl)) fun s6 hs6 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_ld8 ctx (by decide) hs6.1 rfl)) fun s7 hs7 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_jult ctx (by decide) (by decide) hs7.1 rfl))
      fun s8 hs8 => ?_
    have hhi1 : s1.hi = s.hi := by rw [hs1]
    have hm1 : s1.mem = s.mem := by rw [hs1]
    have hstk1 : s1.stk = s.stk := by rw [hs1]
    have hrc1 : s1.retCount = s.retCount := by rw [hs1]
    have hm7 : s7.mem = s.mem :=
      hs7.2.2.2.1.trans (hs6.2.2.2.1.trans (hs5.2.2.2.1.trans (hs4.2.2.2.1.trans
        (hs3.2.2.2.1.trans (hs2.2.2.2.1.trans hm1)))))
    have hhiSz7 : s7.hi.size = s.hi.size :=
      hs7.2.1.trans (hs6.2.1.trans (hs5.2.1.trans (hs4.2.1.trans
        (hs3.2.1.trans (hs2.2.1.trans (by rw [hhi1]))))))
    have hstk7 : s7.stk = s.stk :=
      hs7.2.2.2.2.1.trans (hs6.2.2.2.2.1.trans (hs5.2.2.2.2.1.trans (hs4.2.2.2.2.1.trans
        (hs3.2.2.2.2.1.trans (hs2.2.2.2.2.1.trans hstk1)))))
    have hrc7 : s7.retCount = s.retCount :=
      hs7.2.2.2.2.2.trans (hs6.2.2.2.2.2.trans (hs5.2.2.2.2.2.trans (hs4.2.2.2.2.2.trans
        (hs3.2.2.2.2.2.trans (hs2.2.2.2.2.2.trans hrc1)))))
    have hpres7 : ∀ u, u ≠ 9 → u ≠ 10 → u ≠ 12 → reg s7.hi u = reg s.hi u := by
      intro u h9u h10u h12u
      rw [hs7.2.2.1 u, ite_f h12u, hs6.2.2.1 u, ite_f h12u, hs5.2.2.1 u, ite_f h10u,
        hs4.2.2.1 u, ite_f h10u, hs3.2.2.1 u, ite_f h12u, hs2.2.2.1 u, ite_f h9u, hhi1]
    have hr9_2 : reg s2.hi 9 = jU := by rw [hs2.2.2.1 9, ite_t rfl, hhi1]
    have hr12_3 : reg s3.hi 12 = jU <<< 3 := by rw [hs3.2.2.1 12, ite_t rfl, hr9_2]; rfl
    have hr10_4 : reg s4.hi 10 = r + (jU <<< 3) := by
      rw [hs4.2.2.1 10, ite_t rfl, hs3.2.2.1 5, ite_f (by decide), hs2.2.2.1 5, ite_f (by decide),
        hhi1, hR, hr12_3]
    let rj : UInt64 := UInt64.ofNat (limbAt s.mem (r.toNat + j * 8))
    let bj : UInt64 := UInt64.ofNat (limbAt s.mem (b.toNat + j * 8))
    have hrjN : rj.toNat = limbAt s.mem (r.toNat + j * 8) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (limbAt_lt ..)]
    have hbjN : bj.toNat = limbAt s.mem (b.toNat + j * 8) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (limbAt_lt ..)]
    have hr10_7 : reg s7.hi 10 = rj := by
      rw [hs7.2.2.1 10, ite_f (by decide), hs6.2.2.1 10, ite_f (by decide),
        hs5.2.2.1 10, ite_t rfl, hr10_4, haddrR.2.2, hj1,
        hs4.2.2.2.1, hs3.2.2.2.1, hs2.2.2.2.1, hm1]
    have hr12_6 : reg s6.hi 12 = b + (jU <<< 3) := by
      rw [hs6.2.2.1 12, ite_t rfl, hs5.2.2.1 2, ite_f (by decide), hs4.2.2.1 2, ite_f (by decide),
        hs3.2.2.1 2, ite_f (by decide), hs2.2.2.1 2, ite_f (by decide), hhi1, hB,
        hs5.2.2.1 12, ite_f (by decide), hs4.2.2.1 12, ite_f (by decide), hr12_3]
    have hr12_7 : reg s7.hi 12 = bj := by
      rw [hs7.2.2.1 12, ite_t rfl, hr12_6, haddrB.2.2, hj1,
        hs6.2.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1, hs3.2.2.2.1, hs2.2.2.2.1, hm1]
    have hr9_7 : reg s7.hi 9 = jU := by
      rw [hs7.2.2.1 9, ite_f (by decide), hs6.2.2.1 9, ite_f (by decide),
        hs5.2.2.1 9, ite_f (by decide), hs4.2.2.1 9, ite_f (by decide),
        hs3.2.2.1 9, ite_f (by decide), hr9_2]
    have hloR := limbsNat_lt s.mem r.toNat j
    have hloB := limbsNat_lt s.mem b.toNat j
    have hsnR := limbsNat_snoc s.mem r.toNat j
    have hsnB := limbsNat_snoc s.mem b.toNat j
    by_cases hlt : rj < bj
    · have hltNat : limbAt s.mem (r.toNat + j * 8) < limbAt s.mem (b.toNat + j * 8) := by
        rw [← hrjN, ← hbjN]; exact hlt
      have htotLt : limbsNat s.mem r.toNat (j + 1) < limbsNat s.mem b.toNat (j + 1) := by
        rw [hsnR, hsnB]
        have hmul : limbAt s.mem (r.toNat + j * 8) * 2 ^ (64 * j) + 2 ^ (64 * j) ≤
            limbAt s.mem (b.toNat + j * 8) * 2 ^ (64 * j) := by
          calc limbAt s.mem (r.toNat + j * 8) * 2 ^ (64 * j) + 2 ^ (64 * j)
              = (limbAt s.mem (r.toNat + j * 8) + 1) * 2 ^ (64 * j) := by
                rw [Nat.add_mul, Nat.one_mul]
            _ ≤ limbAt s.mem (b.toNat + j * 8) * 2 ^ (64 * j) := Nat.mul_le_mul_right _ hltNat
        omega
      refine safeExec_refl ?_
      rw [hs8, hr10_7, hr12_7, ite_t hlt]
      exact ⟨by simp [htotLt], hhiSz7, hpres7, hm7, hstk7, hrc7⟩
    · have hpc8 : s8.pc = (entry + UInt32.ofNat 56).toUSize := by
        rw [hs8, hr10_7, hr12_7, ite_f hlt]
      refine safeExec_bind (safeExec_of_pos (exec_juge ctx (by decide) (by decide) hpc8 rfl))
        fun s9 hs9 => ?_
      have hhi8 : s8.hi = s7.hi := by rw [hs8]
      have hm8 : s8.mem = s.mem := by rw [hs8]; exact hm7
      have hstk8 : s8.stk = s.stk := by rw [hs8]; exact hstk7
      have hrc8 : s8.retCount = s.retCount := by rw [hs8]; exact hrc7
      by_cases hle : rj ≤ bj
      · have heqLimb : limbAt s.mem (r.toNat + j * 8) = limbAt s.mem (b.toNat + j * 8) := by
          have h1 : ¬(rj.toNat < bj.toNat) := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
          have h2 : rj.toNat ≤ bj.toNat := hle
          rw [← hrjN, ← hbjN]; omega
        have hpc9 : s9.pc = (entry + UInt32.ofNat 48).toUSize := by
          rw [hs9, hhi8, hr10_7, hr12_7, ite_t hle]
        have hhi9 : s9.hi = s7.hi := by rw [hs9]; exact hhi8
        have hm9 : s9.mem = s.mem := by rw [hs9]; exact hm8
        have hstk9 : s9.stk = s.stk := by rw [hs9]; exact hstk8
        have hrc9 : s9.retCount = s.retCount := by rw [hs9]; exact hrc8
        refine safeExec_bind (bnDiv_cmpLoop ctx hsz hbFit hrFit j s9 (by omega) hpc9
          (hm9 ▸ hmsz) (by rw [hhi9, hpres7 2 (by decide) (by decide) (by decide), hB])
          (by rw [hhi9, hpres7 5 (by decide) (by decide) (by decide), hR])
          (by rw [hhi9, hr9_7, hj1])) fun s10 hs10 => safeExec_refl ?_
        have hcmpIff : (limbsNat s.mem r.toNat j < limbsNat s.mem b.toNat j) ↔
            (limbsNat s.mem r.toNat (j + 1) < limbsNat s.mem b.toNat (j + 1)) := by
          rw [hsnR, hsnB, heqLimb]; omega
        refine ⟨?_, hs10.2.1.trans (hhi9 ▸ hhiSz7),
          fun u h9u h10u h12u => (hs10.2.2.1 u h9u h10u h12u).trans (hhi9 ▸ hpres7 u h9u h10u h12u),
          hs10.2.2.2.1.trans hm9, hs10.2.2.2.2.1.trans hstk9, hs10.2.2.2.2.2.trans hrc9⟩
        rw [hs10.1, hm9]
        by_cases hcj : limbsNat s.mem r.toNat j < limbsNat s.mem b.toNat j
        · simp [hcj, hcmpIff.mp hcj]
        · have hnot' : ¬(limbsNat s.mem r.toNat (j + 1) < limbsNat s.mem b.toNat (j + 1)) :=
            fun h => hcj (hcmpIff.mpr h)
          simp [hcj, hnot']
      · have hgtNat : limbAt s.mem (b.toNat + j * 8) < limbAt s.mem (r.toNat + j * 8) := by
          have : ¬(rj.toNat ≤ bj.toNat) := fun h => hle (UInt64.le_iff_toNat_le.mpr h)
          rw [← hrjN, ← hbjN]; omega
        have hnotLt : ¬(limbsNat s.mem r.toNat (j + 1) < limbsNat s.mem b.toNat (j + 1)) := by
          rw [hsnR, hsnB]
          have hmul : limbAt s.mem (b.toNat + j * 8) * 2 ^ (64 * j) + 2 ^ (64 * j) ≤
              limbAt s.mem (r.toNat + j * 8) * 2 ^ (64 * j) := by
            calc limbAt s.mem (b.toNat + j * 8) * 2 ^ (64 * j) + 2 ^ (64 * j)
                = (limbAt s.mem (b.toNat + j * 8) + 1) * 2 ^ (64 * j) := by
                  rw [Nat.add_mul, Nat.one_mul]
              _ ≤ limbAt s.mem (r.toNat + j * 8) * 2 ^ (64 * j) := Nat.mul_le_mul_right _ hgtNat
          omega
        refine safeExec_refl ?_
        rw [hs9, hhi8, hr10_7, hr12_7, ite_f hle]
        exact ⟨by simp [hnotLt], hhiSz7, hpres7, hm8, hstk8, hrc8⟩

public theorem u64_subb_arith {va vb cin : UInt64} (hcin : cin.toNat ≤ 1) :
    let cin1 : UInt64 := (decide (cin != 0)).toUInt64
    let diff := va - vb - cin1
    let bout : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin1)
    diff.toNat + vb.toNat + cin.toNat = va.toNat + bout.toNat * 2 ^ 64 ∧ bout.toNat ≤ 1 := by
  have hva := va.toNat_lt; have hvb := vb.toNat_lt
  have hcinEq : ((decide (cin != 0)).toUInt64).toNat = cin.toNat := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcin with h0 | h1
    · have hc : cin = 0 := UInt64.toNat.inj h0; subst hc; decide
    · have hc : cin = 1 := UInt64.toNat.inj h1; subst hc; decide
  have hcinU : (decide (cin != 0)).toUInt64 = cin := UInt64.toNat.inj hcinEq
  dsimp only
  rw [hcinU]
  by_cases hlt : va < vb
  · have hltN : va.toNat < vb.toNat := hlt
    have hne : (va == vb) = false := beq_false_of_ne (fun h => by rw [h] at hltN; omega)
    have hbout : ((decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)) = 1 := by
      simp only [hlt, hne, decide_true]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcin with h0 | h1
      · have hc : cin = 0 := UInt64.toNat.inj h0; subst hc; decide
      · have hc : cin = 1 := UInt64.toNat.inj h1; subst hc; decide
    rw [hbout]
    have hsub1 : (va - vb).toNat = 2 ^ 64 + va.toNat - vb.toNat := by
      rw [UInt64.toNat_sub]; omega
    have hle1 : cin ≤ va - vb := by
      rw [UInt64.le_iff_toNat_le, hsub1]; omega
    have hsub2 : (va - vb - cin).toNat = 2 ^ 64 + va.toNat - vb.toNat - cin.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hle1, hsub1]
    rw [hsub2, show (1 : UInt64).toNat = 1 from rfl]; omega
  · have hgeN : vb.toNat ≤ va.toNat := by
      have : ¬(va.toNat < vb.toNat) := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    have hsub1 : (va - vb).toNat = va.toNat - vb.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hgeN)
    by_cases heq : va = vb
    · subst heq
      have hbout : ((decide (va < va)).toUInt64 |||
          ((decide (va == va)).toUInt64 &&& cin)) = cin := by
        simp only [hlt, decide_false, beq_self_eq_true, decide_true]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcin with h0 | h1
        · have hc : cin = 0 := UInt64.toNat.inj h0; subst hc; decide
        · have hc : cin = 1 := UInt64.toNat.inj h1; subst hc; decide
      rw [hbout]
      have hzero : va - va = 0 :=
        UInt64.toNat.inj (by rw [hsub1, show (0 : UInt64).toNat = 0 from rfl]; omega)
      rw [hzero]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcin with h0 | h1
      · have hc : cin = 0 := UInt64.toNat.inj h0; subst hc; simp
      · have hc : cin = 1 := UInt64.toNat.inj h1; subst hc
        rw [show ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 by decide,
          show (1 : UInt64).toNat = 1 from rfl]; omega
    · have hgtN : vb.toNat < va.toNat := by
        have : va.toNat ≠ vb.toNat := fun h => heq (UInt64.toNat.inj h)
        omega
      have hbeqF : (va == vb) = false := beq_false_of_ne heq
      have hbout : ((decide (va < vb)).toUInt64 |||
          ((decide (va == vb)).toUInt64 &&& cin)) = 0 := by
        simp only [hlt, hbeqF, decide_false]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcin with h0 | h1
        · have hc : cin = 0 := UInt64.toNat.inj h0; subst hc; decide
        · have hc : cin = 1 := UInt64.toNat.inj h1; subst hc; decide
      rw [hbout]
      have hle1 : cin ≤ va - vb := by rw [UInt64.le_iff_toNat_le, hsub1]; omega
      have hsub2 : (va - vb - cin).toNat = va.toNat - vb.toNat - cin.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ hle1, hsub1]
      rw [hsub2, show (0 : UInt64).toNat = 0 from rfl]; omega

/-- Subtract loop `[70..77]`: computes `r[j..nb-1] := r[j..nb-1] - b[j..nb-1] - borrow`. -/
public theorem bnDiv_subbLoop {P : Prog} {entry : UInt32} (ctx : CanonCtx P entry)
    {b r nb : UInt64} {mem0 : ByteArray} (hsz : mem0.size < USize.size)
    (hbFit : b.toNat + nb.toNat * 8 ≤ mem0.size) (hrFit : r.toNat + nb.toNat * 8 ≤ mem0.size)
    (hdisjRB : r.toNat + nb.toNat * 8 ≤ b.toNat ∨ b.toNat + nb.toNat * 8 ≤ r.toNat) :
    ∀ (rem : Nat) (s : VM.State),
      s.pc = (entry + UInt32.ofNat 70).toUSize →
      (hmsz : s.mem.size = mem0.size) →
      reg s.hi 2 = b →
      reg s.hi 3 = nb →
      reg s.hi 5 = r →
      (reg s.hi 13).toNat ≤ 1 →
      (reg s.hi 9).toNat + rem = nb.toNat →
      0 < rem →
      SafeExec P s (fun s' =>
        s'.pc = (entry + UInt32.ofNat 78).toUSize ∧
        s'.hi.size = s.hi.size ∧
        (∀ u, u ≠ 9 → u ≠ 10 → u ≠ 12 → u ≠ 13 → u ≠ 14 → reg s'.hi u = reg s.hi u) ∧
        (reg s'.hi 13).toNat ≤ 1 ∧
        ∃ (hsz' : s'.mem.size = mem0.size),
          limbsNat s'.mem (r.toNat + (reg s.hi 9).toNat * 8) rem +
              limbsNat s.mem (b.toNat + (reg s.hi 9).toNat * 8) rem + (reg s.hi 13).toNat =
            limbsNat s.mem (r.toNat + (reg s.hi 9).toNat * 8) rem +
              (reg s'.hi 13).toNat * 2 ^ (64 * rem) ∧
          (∀ j (hj : j < mem0.size),
            (j < r.toNat + (reg s.hi 9).toNat * 8 ∨ r.toNat + nb.toNat * 8 ≤ j) →
            s'.mem[j]'(hsz' ▸ hj) = s.mem[j]'(hmsz ▸ hj)) ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount)
  | 0, _, _, _, _, _, _, _, _, hpos => by omega
  | rem + 1, s, hpc, hmsz, hB, hNb, hR, hcLe, hsum, _ => by
    let idx := reg s.hi 9
    let cin := reg s.hi 13
    have hidx_eq : reg s.hi 9 = idx := rfl
    have hcin_eq : reg s.hi 13 = cin := rfl
    rw [hidx_eq] at hsum ⊢
    rw [hcin_eq] at hcLe ⊢
    have hidxLt : idx.toNat < nb.toNat := by omega
    have haddrR := u64_addr_toUSize hsz (base := r) (idx := idx) (by omega)
    have haddrB := u64_addr_toUSize hsz (base := b) (idx := idx) (by omega)
    refine safeExec_bind (safeExec_of_pos (exec_shlI ctx (by decide) hpc rfl)) fun s1 hs1 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_addM ctx (by decide) hs1.1 rfl)) fun s2 hs2 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_ld8 ctx (by decide) hs2.1 rfl)) fun s3 hs3 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_addM ctx (by decide) hs3.1 rfl)) fun s4 hs4 => ?_
    refine safeExec_bind (safeExec_of_pos (exec_ld8 ctx (by decide) hs4.1 rfl)) fun s5 hs5 => ?_
    refine safeExec_bind (safeExec_of_pos (step_subb ctx (by decide) hs5.1 (by decide) rfl))
      fun s6 hs6 => ?_
    refine safeExec_bind (safeExec_of_pos (step_st8 ctx (by decide) hs6.1 rfl)) fun s7 hs7 => ?_
    obtain ⟨hfit7, hpc7, hhi7, hmem7, hstk7, hrc7⟩ := hs7
    refine safeExec_bind (safeExec_of_pos (step_incjlt ctx (by decide) (by decide) hpc7
      (by decide) rfl)) fun s8 hs8 => ?_
    have hm6 : s6.mem = s.mem :=
      hs6.2.2.2.1.trans (hs5.2.2.2.1.trans (hs4.2.2.2.1.trans
        (hs3.2.2.2.1.trans (hs2.2.2.2.1.trans hs1.2.2.2.1))))
    have hr12_1 : reg s1.hi 12 = idx <<< 3 := by rw [hs1.2.2.1 12, ite_t rfl]; rfl
    have hr10_2 : reg s2.hi 10 = r + (idx <<< 3) := by
      rw [hs2.2.2.1 10, ite_t rfl, hs1.2.2.1 5, ite_f (by decide), hR, hr12_1]
    let rj : UInt64 := UInt64.ofNat (limbAt s.mem (r.toNat + idx.toNat * 8))
    let bj : UInt64 := UInt64.ofNat (limbAt s.mem (b.toNat + idx.toNat * 8))
    have hrjN : rj.toNat = limbAt s.mem (r.toNat + idx.toNat * 8) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (limbAt_lt ..)]
    have hbjN : bj.toNat = limbAt s.mem (b.toNat + idx.toNat * 8) := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (limbAt_lt ..)]
    have hr14_3 : reg s3.hi 14 = rj := by
      rw [hs3.2.2.1 14, ite_t rfl, hr10_2, haddrR.2.2, hs2.2.2.2.1, hs1.2.2.2.1]
    have hr12_4 : reg s4.hi 12 = b + (idx <<< 3) := by
      rw [hs4.2.2.1 12, ite_t rfl, hs3.2.2.1 2, ite_f (by decide), hs2.2.2.1 2, ite_f (by decide),
        hs1.2.2.1 2, ite_f (by decide), hB, hs3.2.2.1 12, ite_f (by decide),
        hs2.2.2.1 12, ite_f (by decide), hr12_1]
    have hr12_5 : reg s5.hi 12 = bj := by
      rw [hs5.2.2.1 12, ite_t rfl, hr12_4, haddrB.2.2,
        hs4.2.2.2.1, hs3.2.2.2.1, hs2.2.2.2.1, hs1.2.2.2.1]
    have hr14_5 : reg s5.hi 14 = rj := by
      rw [hs5.2.2.1 14, ite_f (by decide), hs4.2.2.1 14, ite_f (by decide), hr14_3]
    have hr13_5 : reg s5.hi 13 = cin := by
      rw [hs5.2.2.1 13, ite_f (by decide), hs4.2.2.1 13, ite_f (by decide),
        hs3.2.2.1 13, ite_f (by decide), hs2.2.2.1 13, ite_f (by decide),
        hs1.2.2.1 13, ite_f (by decide)]
    let cin1 : UInt64 := (decide (cin != 0)).toUInt64
    let diff := rj - bj - cin1
    let bout : UInt64 := (decide (rj < bj)).toUInt64 ||| ((decide (rj == bj)).toUInt64 &&& cin1)
    have hr12_6 : reg s6.hi 12 = diff := by
      rw [hs6.2.2.1 12, ite_f (by decide), ite_t rfl, hr14_5, hr12_5, hr13_5]
    have hr13_6 : reg s6.hi 13 = bout := by
      rw [hs6.2.2.1 13, ite_t rfl, hr14_5, hr12_5, hr13_5]
    have hr10_6 : reg s6.hi 10 = r + (idx <<< 3) := by
      rw [hs6.2.2.1 10, ite_f (by decide), ite_f (by decide),
        hs5.2.2.1 10, ite_f (by decide), hs4.2.2.1 10, ite_f (by decide),
        hs3.2.2.1 10, ite_f (by decide), hr10_2]
    have hr9_7 : reg s7.hi 9 = idx := by
      rw [hhi7, hs6.2.2.1 9, ite_f (by decide), ite_f (by decide),
        hs5.2.2.1 9, ite_f (by decide), hs4.2.2.1 9, ite_f (by decide),
        hs3.2.2.1 9, ite_f (by decide), hs2.2.2.1 9, ite_f (by decide),
        hs1.2.2.1 9, ite_f (by decide)]
    have hr3_7 : reg s7.hi 3 = nb := by
      rw [hhi7, hs6.2.2.1 3, ite_f (by decide), ite_f (by decide),
        hs5.2.2.1 3, ite_f (by decide), hs4.2.2.1 3, ite_f (by decide),
        hs3.2.2.1 3, ite_f (by decide), hs2.2.2.1 3, ite_f (by decide),
        hs1.2.2.1 3, ite_f (by decide), hNb]
    have hpresU : ∀ u, u ≠ 9 → u ≠ 10 → u ≠ 12 → u ≠ 13 → u ≠ 14 → reg s8.hi u = reg s.hi u := by
      intro u h9 h10 h12 h13 h14
      rw [hs8.2.2.1 u, ite_f h9, hhi7, hs6.2.2.1 u, ite_f h13, ite_f h12,
        hs5.2.2.1 u, ite_f h12, hs4.2.2.1 u, ite_f h12, hs3.2.2.1 u, ite_f h14,
        hs2.2.2.1 u, ite_f h10, hs1.2.2.1 u, ite_f h12]
    have hmsz8 : s8.mem.size = mem0.size := by
      rw [hs8.2.2.2.1, hmem7, ByteArray.size_usetUInt64LE, hm6, hmsz]
    have hfitS : (r + (idx <<< 3)).toUSize.toNat + 8 ≤ s.mem.size := by
      rw [hmsz, haddrR.2.2]; omega
    have hmem8_eq : s8.mem = s.mem.usetUInt64LE (r + (idx <<< 3)).toUSize diff hfitS := by
      rw [hs8.2.2.2.1, hmem7]
      exact usetUInt64LE_congr hm6 (congrArg UInt64.toUSize hr10_6) hr12_6
    have hlimbNew : limbAt s8.mem (r.toNat + idx.toNat * 8) = diff.toNat := by
      rw [hmem8_eq, ← haddrR.2.2, limbAt_uset_self _ (hmsz ▸ hsz)]
    have hdisj8 : ∀ j (hj : j < mem0.size),
        (j < r.toNat + idx.toNat * 8 ∨ r.toNat + (idx.toNat + 1) * 8 ≤ j) →
        s8.mem[j]'(hmsz8 ▸ hj) = s.mem[j]'(hmsz ▸ hj) := by
      intro j hj hd
      have hj' : j < (s.mem.usetUInt64LE (r + (idx <<< 3)).toUSize diff hfitS).size := by
        rw [ByteArray.size_usetUInt64LE, hmsz]; exact hj
      rw [getElem_eq_of_eq hmem8_eq (hmsz8 ▸ hj) hj', ByteArray.getElem_usetUInt64LE]
      have hnot : ¬((r + (idx <<< 3)).toUSize.toNat ≤ j ∧
          j < (r + (idx <<< 3)).toUSize.toNat + 8) := by rw [haddrR.2.2]; omega
      rw [ite_f hnot]
    have hsubArith := u64_subb_arith (va := rj) (vb := bj) (cin := cin) hcLe
    have hidx1 : (idx + 1).toNat = idx.toNat + 1 := by
      have husz : USize.size ≤ 2 ^ 64 := USize.size_le
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hr9_8 : reg s8.hi 9 = idx + 1 := by rw [hs8.2.2.1 9, ite_t rfl, hr9_7]
    have hr13_8 : reg s8.hi 13 = bout := by rw [hs8.2.2.1 13, ite_f (by decide), hhi7, hr13_6]
    have hhiSz8 : s8.hi.size = s.hi.size :=
      hs8.2.1.trans (hhi7 ▸ hs6.2.1.trans (hs5.2.1.trans (hs4.2.1.trans
        (hs3.2.1.trans (hs2.2.1.trans hs1.2.1)))))
    have hstk8 : s8.stk = s.stk :=
      hs8.2.2.2.2.1.trans (hstk7.trans (hs6.2.2.2.2.1.trans (hs5.2.2.2.2.1.trans
        (hs4.2.2.2.2.1.trans (hs3.2.2.2.2.1.trans (hs2.2.2.2.2.1.trans hs1.2.2.2.2.1))))))
    have hrc8 : s8.retCount = s.retCount :=
      hs8.2.2.2.2.2.trans (hrc7.trans (hs6.2.2.2.2.2.trans (hs5.2.2.2.2.2.trans
        (hs4.2.2.2.2.2.trans (hs3.2.2.2.2.2.trans (hs2.2.2.2.2.2.trans hs1.2.2.2.2.2))))))
    cases rem with
    | zero =>
      have hnotlt : ¬(idx + 1 < nb) := by rw [UInt64.lt_iff_toNat_lt, hidx1]; omega
      have hpc8 : s8.pc = (entry + UInt32.ofNat 78).toUSize := by
        have h := hs8.1
        rw [hr9_7, hr3_7, ite_f hnotlt] at h; exact h
      refine safeExec_refl ⟨hpc8, hhiSz8, hpresU, by rw [hr13_8]; exact hsubArith.2, hmsz8, ?_,
        fun j hj hd => hdisj8 j hj (by rcases hd with hlt | hge <;> omega), hstk8, hrc8⟩
      simp only [limbsNat, Nat.zero_mul, Nat.add_zero]
      rw [hlimbNew, hr13_8, ← hrjN, ← hbjN]
      exact hsubArith.1
    | succ rem' =>
      have hlt8 : idx + 1 < nb := UInt64.lt_iff_toNat_lt.mpr (by rw [hidx1]; omega)
      have hpc8 : s8.pc = (entry + UInt32.ofNat 70).toUSize := by
        have h := hs8.1
        rw [hr9_7, hr3_7, ite_t hlt8] at h; exact h
      refine safeExec_bind (bnDiv_subbLoop ctx hsz hbFit hrFit hdisjRB (rem' + 1) s8 hpc8 hmsz8
        (by rw [hpresU 2 (by decide) (by decide) (by decide) (by decide) (by decide), hB])
        (by rw [hpresU 3 (by decide) (by decide) (by decide) (by decide) (by decide), hNb])
        (by rw [hpresU 5 (by decide) (by decide) (by decide) (by decide) (by decide), hR])
        (by rw [hr13_8]; exact hsubArith.2) (by rw [hr9_8, hidx1]; omega) (by omega))
        fun s9 hs9 => safeExec_refl ?_
      have hsz9 := hs9.2.2.2.2.1
      have hlimb0_9 : limbAt s9.mem (r.toNat + idx.toNat * 8) = diff.toNat := by
        have hcon : limbAt s9.mem (r.toNat + idx.toNat * 8) =
            limbAt s8.mem (r.toNat + idx.toNat * 8) := by
          apply limbAt_congr (hsz9.trans hmsz8.symm) (by rw [hsz9]; omega) (hsz9 ▸ hsz)
          intro j hj1 hj2
          exact hs9.2.2.2.2.2.2.1 j (by omega) (Or.inl (by rw [hr9_8, hidx1]; omega))
        exact hcon.trans hlimbNew
      have htailR : limbsNat s8.mem (r.toNat + idx.toNat * 8 + 8) (rem' + 1) =
          limbsNat s.mem (r.toNat + idx.toNat * 8 + 8) (rem' + 1) := by
        apply limbsNat_congr (hmsz8.trans hmsz.symm) (by rw [hmsz8]; omega) (hmsz8 ▸ hsz)
        intro j hj1 hj2
        exact hdisj8 j (by omega) (Or.inr (by omega))
      have htailB : limbsNat s8.mem (b.toNat + idx.toNat * 8 + 8) (rem' + 1) =
          limbsNat s.mem (b.toNat + idx.toNat * 8 + 8) (rem' + 1) := by
        apply limbsNat_congr (hmsz8.trans hmsz.symm) (by rw [hmsz8]; omega) (hmsz8 ▸ hsz)
        intro j hj1 hj2
        exact hdisj8 j (by omega) (by rcases hdisjRB with h1 | h2 <;> omega)
      refine ⟨hs9.1, hs9.2.1.trans hhiSz8,
        fun u h9 h10 h12 h13 h14 => (hs9.2.2.1 u h9 h10 h12 h13 h14).trans
          (hpresU u h9 h10 h12 h13 h14),
        hs9.2.2.2.1, hsz9, ?_,
        fun j hj hd => (hs9.2.2.2.2.2.2.1 j hj
          (by rw [hr9_8, hidx1]; rcases hd with hlt | hge <;> omega)).trans
          (hdisj8 j hj (by rcases hd with hlt | hge <;> omega)),
        hs9.2.2.2.2.2.2.2.1.trans hstk8, hs9.2.2.2.2.2.2.2.2.trans hrc8⟩
      have hrec := hs9.2.2.2.2.2.1
      rw [hr9_8, hidx1, hr13_8,
        show r.toNat + (idx.toNat + 1) * 8 = r.toNat + idx.toNat * 8 + 8 by omega,
        show b.toNat + (idx.toNat + 1) * 8 = b.toNat + idx.toNat * 8 + 8 by omega,
        htailR, htailB] at hrec
      rw [limbsNat_step _ _ (rem' + 1), limbsNat_step _ _ (rem' + 1), limbsNat_step _ _ (rem' + 1),
        hlimb0_9]
      rw [show 64 * (rem' + 1 + 1) = 64 * (rem' + 1) + 64 by omega, Nat.pow_add, ← Nat.mul_assoc]
      have hmul := congrArg (· * 2 ^ 64) hrec
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hmul
      have hsa := hsubArith.1
      rw [hrjN, hbjN] at hsa
      dsimp only [diff, bout, cin1] at hmul ⊢
      omega

end LeanQbe.T.FastInterp
