/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64
public import LeanQbe.T.FastInterp.VMStep
public import LeanQbe.T.FastInterp.CallBank
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
public import LeanQbe.T.FastInterp.SuperOpLemmas

/-!
# Packed 8-Byte Bytecode VM Environment, Step Relation, & Termination Spec (`Pack64VMStepSpec`)

Defines `PackEnv` (including runtime-opaque `step2 := 8` to defeat LLVM `MachineSink` +
`BranchFolding::TailMerge` double-jump hubs), `mkPackEnv`, `PackOut`, the multi-step
`PackedStepRel` relation, and the unified `PackHaltsByte` / `PackLtByte` / `PackStepSpec` /
`PackLoopInv` / `PackLoopCfg` / `PackLoopLt` / `PackStepOutSpec` termination and refinement
scaffolding shared by `Pack64VMStep`, `Pack64VMStepSound`, `Pack64VM`, and `Pack64Lemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-- Immutable packed VM runtime environment (`fns`, 64-bit `consts` pool, `cold` escape table,
unified `stdKernels` side-table for opcode `130`, runtime-opaque byte stride `step2 := 8`,
resolved `callTables` for opcode `131`, and per-function `fnStackBytes` for `call`/`ret`). -/
public structure PackEnv where
  fns : Array FnInfo
  consts : ByteArray
  cold : Array Instr
  stdKernels : Array StdKernelEntry := #[]
  step2 : USize := 8
  callTables : Array (Array UInt32) := #[]
  fnStackBytes : Array UInt32 := #[]
  stackActive : Bool := false
  roBase : UInt64 := 0
  deriving Inhabited

/-- Materialize the runtime `PackEnv` for a validated `PackedProg`. -/
@[expose, inline] public def mkPackEnv (pp : PackedProg) : PackEnv :=
  ⟨pp.fns, pp.consts, pp.cold, pp.stdKernels, 8, pp.callTables, pp.fnStackBytes,
    !pp.fnStackBytes.isEmpty, pp.roBase⟩

/-- Scale an unscaled `BankOut` next PC (`pc`) into a pre-scaled byte offset (`pc <<< 3`). -/
@[expose, always_inline] public def bankOutToByte : BankOut → BankOut
  | .done rs mem => .done rs mem
  | .next pc hi mem bank => .next (pc <<< 3) hi mem bank

/-- Dispatch outcome for `stepPacked`.
`doCall`, `doRet`, `doKernel`, and `doCold` carry `pcNext = pcByte + env.step2` and are eliminated
at compile time when `stepPacked` inlines into `runPackedLoop`, keeping `pcByte` dead across the
dispatch switch and turning cold/call/ret/kernel paths into zero-allocation 6-argument sibling tail
calls (`*KNext`). -/
public inductive PackOut where
  | done (res : List UInt64) (mem : ByteArray)
  | next (pc : USize) (hi mem : ByteArray) (bank : CallBank)
  | doCall (pcNext : USize)
  | doCallTable (pcNext : USize)
  | doRet (pcNext : USize)
  | doKernel (pcNext : USize)
  | doCold (pcNext : USize)

@[expose, always_inline] public def PackOut.ofBankOut : BankOut → PackOut
  | .done rs mem => .done rs mem
  | .next pc hi mem bank => .next pc hi mem bank

/-! ## Byte-PC Arithmetic & Base Decode Helpers -/

public theorem pack_pc_shl3_u (pc : USize) : pc <<< 3 = pc * 8 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h3 : (3 : USize).toNat = 3 := by
    change 3 % USize.size = 3
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 3 < 2 ^ System.Platform.numBits))
  have h8 : (8 : USize).toNat = 8 := by
    change 8 % USize.size = 8
    exact Nat.mod_eq_of_lt
      (by simpa [USize.size] using (by omega : 8 < 2 ^ System.Platform.numBits))
  have h3mod : 3 % System.Platform.numBits = 3 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  apply USize.toNat.inj
  rw [USize.toNat_shiftLeft, USize.toNat_mul, h3, h8, h3mod, Nat.shiftLeft_eq]

public theorem pack_pcByte_add8_u (pc : USize) : (pc + 1) * 8 = pc * 8 + 8 := by
  apply USize.toBitVec_inj.mp
  have h1 : ((1 : USize) : USize).toBitVec = 1#System.Platform.numBits := rfl
  have h8 : ((8 : USize) : USize).toBitVec = 8#System.Platform.numBits := rfl
  rw [USize.toBitVec_mul, USize.toBitVec_add, USize.toBitVec_add, USize.toBitVec_mul, h1, h8,
    BitVec.add_mul]
  simp

public theorem pack_pcByte_add16_u (pc : USize) : (pc + 2) * 8 = pc * 8 + 16 := by
  apply USize.toBitVec_inj.mp
  have h2 : ((2 : USize) : USize).toBitVec = 2#System.Platform.numBits := rfl
  have h8 : ((8 : USize) : USize).toBitVec = 8#System.Platform.numBits := rfl
  have h16 : ((16 : USize) : USize).toBitVec = 16#System.Platform.numBits := rfl
  rw [USize.toBitVec_mul, USize.toBitVec_add, USize.toBitVec_add, USize.toBitVec_mul, h2, h8, h16,
    BitVec.add_mul]
  have hmul : (2#System.Platform.numBits) * (8#System.Platform.numBits) =
      16#System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [hmul]

public theorem pack_pcByte_add24_u (pc : USize) : (pc + 3) * 8 = pc * 8 + 24 := by
  apply USize.toBitVec_inj.mp
  have h3 : ((3 : USize) : USize).toBitVec = 3#System.Platform.numBits := rfl
  have h8 : ((8 : USize) : USize).toBitVec = 8#System.Platform.numBits := rfl
  have h24 : ((24 : USize) : USize).toBitVec = 24#System.Platform.numBits := rfl
  rw [USize.toBitVec_mul, USize.toBitVec_add, USize.toBitVec_add, USize.toBitVec_mul, h3, h8, h24,
    BitVec.add_mul]
  have hmul : (3#System.Platform.numBits) * (8#System.Platform.numBits) =
      24#System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [hmul]

public theorem pack_pcNext_sub8 (pcByte : USize) : (pcByte + 8) - 8 = pcByte := by
  apply USize.toBitVec_inj.mp
  rw [USize.toBitVec_sub, USize.toBitVec_add, BitVec.add_sub_cancel]

public theorem pack_pc_add1_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 1 < P.code.size) :
    (pc + 1).toNat = pc.toNat + 1 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h1_lt : 1 < 2 ^ System.Platform.numBits := by omega
  have hsum : pc.toNat + 1 < 2 ^ System.Platform.numBits := by omega
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using h1_lt)
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt hsum]

public theorem pack_pc_add2_toNat {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat + 2 < P.code.size) :
    (pc + 2).toNat = pc.toNat + 2 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h2_lt : 2 < 2 ^ System.Platform.numBits := by omega
  have hsum : pc.toNat + 2 < 2 ^ System.Platform.numBits := by omega
  have h2 : (2 : USize).toNat = 2 := by
    change 2 % USize.size = 2
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using h2_lt)
  rw [USize.toNat_add, h2, Nat.mod_eq_of_lt hsum]

public theorem superDescOfOp?_baseKind (k : BaseKind) : superDescOfOp? k.opcode = none := by
  cases k <;> decide

public theorem pb0_eq_getElem {w : ByteArray} {off : USize} {idx : Nat}
    (hf : off.toNat + 8 ≤ w.size) (hi : idx = off.toNat) :
    @pb0 w off hf = w[idx]'(by omega) := by
  cases hi; rfl

public theorem decodeBase_of_op {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pc : USize} (hpc : pc.toNat < P.code.size)
    (hf : (pc * 8).toNat + 8 ≤ w.size) {op : UInt8}
    (hOp : @pb0 w (pc * 8) hf = op) (hns : superDescOfOp? op = none) :
    decodeWord w pp.consts pp.cold (pc * 8) hf
      (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) = some (P.code.uget pc hpc) := by
  subst hw
  exact decodeWord_of_checkPacked_base hchk hpc (hOp ▸ hns)

/-! ## Multi-Step `PackedStepRel` Relation -/

/-- Multi-step transition relation connecting `stepPacked` (`1`, `2`, `3`, or `n` VM steps for
macro-ops such as `StdKernel`) to `stepBank`. -/
public inductive PackedStepRel (P : Prog) : BankCfg → BankOut → Prop where
  | one {c : BankCfg} (hc : BankSafe P c) (out : BankOut) :
      stepBank P c hc = out → PackedStepRel P c out
  | trans {c c1 : BankCfg} (hc : BankSafe P c)
      (h1 : stepBank P c hc = .next c1.pc c1.hi c1.mem c1.bank) (out : BankOut) :
      PackedStepRel P c1 out → PackedStepRel P c out

private theorem packedStepRel_append_aux {P : Prog} {c : BankCfg} {out1 : BankOut}
    (h1 : PackedStepRel P c out1) :
    ∀ {c1 : BankCfg} {out2 : BankOut},
      out1 = .next c1.pc c1.hi c1.mem c1.bank →
      PackedStepRel P c1 out2 → PackedStepRel P c out2 := by
  induction h1 with
  | one hc _ hstep =>
    intro c1 out2 hout h2
    exact .trans hc (hstep.trans hout) out2 h2
  | trans hc hs _ _ ih =>
    intro c1 out2 hout h2
    exact .trans hc hs out2 (ih hout h2)

/-- Transitive composition of two `PackedStepRel` chains (`n`-step macro-op building block). -/
public theorem PackedStepRel.append {P : Prog} {c c1 : BankCfg} {out : BankOut}
    (h1 : PackedStepRel P c (.next c1.pc c1.hi c1.mem c1.bank))
    (h2 : PackedStepRel P c1 out) :
    PackedStepRel P c out :=
  packedStepRel_append_aux h1 rfl h2

/-- Explicit `(n + 1)`-step `stepBank` chain builder for `PackedStepRel`. -/
public theorem PackedStepRel.of_bankSteps {P : Prog} :
    ∀ (n : Nat) (f : Nat → BankCfg),
      (∀ i, i ≤ n → ∃ hc : BankSafe P (f i),
        stepBank P (f i) hc =
          .next (f (i + 1)).pc (f (i + 1)).hi (f (i + 1)).mem (f (i + 1)).bank) →
      PackedStepRel P (f 0)
        (.next (f (n + 1)).pc (f (n + 1)).hi (f (n + 1)).mem (f (n + 1)).bank)
  | 0, f, hsteps => by
    obtain ⟨hc, hs⟩ := hsteps 0 (Nat.le_refl 0)
    exact .one hc _ hs
  | n + 1, f, hsteps => by
    obtain ⟨hc, hs⟩ := hsteps 0 (Nat.zero_le _)
    have hrest := PackedStepRel.of_bankSteps n (fun i => f (i + 1))
      (fun i hi => hsteps (i + 1) (Nat.succ_le_succ hi))
    exact .trans hc hs _ hrest

/-- `n`-iteration induction harness for `PackedStepRel`: composes `n + 1` consecutive multi-step
transitions preserving `Inv`. -/
public theorem PackedStepRel.of_iter {P : Prog} (Inv : Nat → BankCfg → Prop)
    (hstep : ∀ i c, Inv (i + 1) c →
      ∃ c', PackedStepRel P c (.next c'.pc c'.hi c'.mem c'.bank) ∧ Inv i c') :
    ∀ (n : Nat) (c : BankCfg), Inv (n + 1) c →
      ∃ cEnd, PackedStepRel P c (.next cEnd.pc cEnd.hi cEnd.mem cEnd.bank) ∧ Inv 0 cEnd
  | 0, c, hinv => hstep 0 c hinv
  | n + 1, c, hinv => by
    obtain ⟨c1, hrel1, hinv1⟩ := hstep (n + 1) c hinv
    obtain ⟨cEnd, hrel2, hinv0⟩ := PackedStepRel.of_iter Inv hstep n c1 hinv1
    exact ⟨cEnd, hrel1.append hrel2, hinv0⟩

/-- Exact-step predecessor extraction for `BankHaltsIn`. -/
public theorem bankHaltsIn_step_pred {P : Prog} {n : Nat} {c : BankCfg}
    (hn : BankHaltsIn P n c) (hc : BankSafe P c)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hstep : stepBank P c hc = .next pc' hi' mem' bank') :
    ∃ m, n = m + 1 ∧ BankHaltsIn P m ⟨pc', hi', mem', bank'⟩ := by
  cases hn with
  | zero hc0 hdone =>
    obtain ⟨rs, mem, hd⟩ := hdone
    have hEq : BankOut.done rs mem = .next pc' hi' mem' bank' := hd.symm.trans hstep
    cases hEq
  | succ hc0 hnext =>
    exact ⟨_, rfl, hnext pc' hi' mem' bank' hstep⟩

/-- Memory-size preservation along any `n`-step `PackedStepRel` derivation. -/
public theorem PackedStepRel.mem_size {P : Prog} {c : BankCfg} {out : BankOut}
    (hrel : PackedStepRel P c out) :
    match out with
    | .done _ mem' => mem'.size = c.mem.size
    | .next _ _ mem' _ => mem'.size = c.mem.size := by
  induction hrel with
  | one hc out' hstep =>
    have hsz := stepBank_mem_size P _ hc
    rw [hstep] at hsz
    cases out' <;> exact hsz
  | trans hc h1 out' _ ih =>
    have hsz1 := stepBank_mem_size P _ hc
    rw [h1] at hsz1
    cases out' with
    | done _ _ => exact ih.trans hsz1
    | next _ _ _ _ => exact ih.trans hsz1

private theorem packedStepRel_next_aux {P : Prog} {c : BankCfg} {out : BankOut}
    (hrel : PackedStepRel P c out) (h : BankHalts P c)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hout : out = .next pc' hi' mem' bank') :
    ∃ h' : BankHalts P ⟨pc', hi', mem', bank'⟩,
      Relation.TransGen (BankRel P) ⟨⟨pc', hi', mem', bank'⟩, h'⟩ ⟨c, h⟩ := by
  induction hrel with
  | one hc _ hstep =>
    have hstep' : stepBank P _ hc = .next pc' hi' mem' bank' := hstep.trans hout
    exact ⟨h.next hstep', Relation.TransGen.single hstep'⟩
  | trans hc h1 _ rest ih =>
    have h1' := h.next h1
    obtain ⟨h', htr⟩ := ih h1' hout
    exact ⟨h', Relation.TransGen.tail htr h1⟩

/-- Stepping forward along `PackedStepRel` preserves `BankHalts` and descends in
`Relation.TransGen (BankRel P)`. -/
public theorem PackedStepRel.next {P : Prog} {c : BankCfg} (h : BankHalts P c)
    {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hrel : PackedStepRel P c (.next pc' hi' mem' bank')) :
    ∃ h' : BankHalts P ⟨pc', hi', mem', bank'⟩,
      Relation.TransGen (BankRel P) ⟨⟨pc', hi', mem', bank'⟩, h'⟩ ⟨c, h⟩ :=
  packedStepRel_next_aux hrel h rfl

/-! ## Unified `PackHaltsByte` / `PackLtByte` / `PackStepSpec` Scaffolding -/

/-- Exact `n`-step halting invariant connecting a concrete `VM.State` to a `BankCfg` via
`PackStateRel` (supports base ops, superops, and `StdKernel`). -/
@[expose] public def PackHaltsAt (P : Prog) (n : Nat) (c : BankCfg) : Prop :=
  ∃ s : VM.State, VM.SafeHaltsIn P n s ∧ PackStateRel P s c

/-- Pre-scaled byte-PC halting invariant (`pcByte = pc * 8`) for `runPackedLoop` and `stepPacked`,
erasing unscaled `pc` from the 6-argument C ABI. -/
@[expose] public def PackHaltsByte (P : Prog) (pcByte : USize) (hi mem : ByteArray)
    (bank : CallBank) : Prop :=
  ∃ (pc : USize) (n : Nat), pcByte = pc * 8 ∧ PackHaltsAt P n ⟨pc, hi, mem, bank⟩

public theorem packHaltsAt_bankHaltsIn {P : Prog} :
    ∀ {n : Nat} {c : BankCfg}, PackHaltsAt P n c → BankHaltsIn P n c
  | 0, c, ⟨s, .zero hs hdone, hsr⟩ => by
    obtain ⟨rs, mem, hd⟩ := hdone
    obtain ⟨hc, hmatch⟩ := stepBank_preserves_packStateRel hs hsr
    rw [hd] at hmatch
    cases hB : stepBank P c hc with
    | next _ _ _ _ => rw [hB] at hmatch; exact False.elim hmatch
    | done rsB memB => exact .zero hc ⟨rsB, memB, hB⟩
  | n + 1, c, ⟨s, .succ hs hnext, hsr⟩ => by
    obtain ⟨hc, hmatch⟩ := stepBank_preserves_packStateRel hs hsr
    refine .succ hc fun pc' hi' mem' bank' hB => ?_
    rw [hB] at hmatch
    cases hA : VM.stepSafe P s hs with
    | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
    | next s' =>
      rw [hA] at hmatch
      exact packHaltsAt_bankHaltsIn ⟨s', hnext s' hA, hmatch⟩

public theorem packHaltsAt_bankHalts {P : Prog} {n : Nat} {c : BankCfg}
    (h : PackHaltsAt P n c) : BankHalts P c :=
  ⟨n, packHaltsAt_bankHaltsIn h⟩

public theorem packHaltsByte_pc_eq {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pcByte pc : USize} {hi mem : ByteArray} {bank : CallBank} {n : Nat}
    (hpcByte : pcByte = pc * 8) (h : PackHaltsAt P n ⟨pc, hi, mem, bank⟩) :
    pcByte >>> 3 = pc := by
  have hc := (packHaltsAt_bankHalts h).bankSafe
  rw [hpcByte]
  exact pack_pcByte_shr3 hm hc.hpc

public theorem packHaltsByte_pcByte {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hp : PackHaltsByte P pcByte hi mem bank) :
    pcByte = (pcByte >>> 3) * 8 := by
  obtain ⟨pc, n, hpcB, hat⟩ := hp
  rw [packHaltsByte_pc_eq hm hpcB hat]
  exact hpcB

public theorem packHaltsByte_bankHalts {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hp : PackHaltsByte P pcByte hi mem bank) :
    BankHalts P ⟨pcByte >>> 3, hi, mem, bank⟩ := by
  obtain ⟨pc, n, hpcB, hat⟩ := hp
  rw [packHaltsByte_pc_eq hm hpcB hat]
  exact packHaltsAt_bankHalts hat

public theorem packHaltsByte_bankSafe {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hp : PackHaltsByte P pcByte hi mem bank) :
    BankSafe P ⟨pcByte >>> 3, hi, mem, bank⟩ :=
  (packHaltsByte_bankHalts hm hp).bankSafe

public theorem pb0_off_eq {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) :
    @pb0 w o1 h1 = @pb0 w o2 h2 := by cases heq; rfl

public theorem pb1_off_eq {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit) :
    pb1 w o1 h1 hz = pb1 w o2 h2 hz := by cases heq; rfl

public theorem pfn23_off_eq {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit) :
    pfn23 w o1 h1 hz = pfn23 w o2 h2 hz := by cases heq; rfl

public theorem decodeWord_off_eq {w consts : ByteArray} {cold : Array Instr}
    {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < packWordsLimit) :
    decodeWord w consts cold o1 h1 hz = decodeWord w consts cold o2 h2 hz := by cases heq; rfl

public theorem decodeBaseWord_off_eq {k : BaseKind} {w : ByteArray} {o1 o2 : USize}
    (heq : o1 = o2) (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size)
    (hz : w.size < superWordsLimit) :
    decodeBaseWord k w o1 h1 hz = decodeBaseWord k w o2 h2 hz := by cases heq; rfl

public theorem simm_off_eq {w : ByteArray} {o1 o2 : USize} (heq : o1 = o2)
    (h1 : o1.toNat + 8 ≤ w.size) (h2 : o2.toNat + 8 ≤ w.size) (hz : w.size < superWordsLimit) :
    simm w o1 h1 hz = simm w o2 h2 hz := by cases heq; rfl

public theorem decodeBase_of_op_byte {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {pcByte : USize} (hpc : (pcByte >>> 3).toNat < P.code.size)
    (hpcB : pcByte = (pcByte >>> 3) * 8)
    (hf : pcByte.toNat + 8 ≤ w.size) {op : UInt8}
    (hOp : @pb0 w pcByte hf = op) (hns : superDescOfOp? op = none) :
    decodeWord w pp.consts pp.cold pcByte hf
      (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1) =
      some (P.code.uget (pcByte >>> 3) hpc) := by
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf
  have hOp' : @pb0 w ((pcByte >>> 3) * 8) hf' = op := (pb0_off_eq hpcB.symm hf' hf).trans hOp
  have hd := decodeBase_of_op hchk hw hpc hf' hOp' hns
  exact (decodeWord_off_eq hpcB hf hf' _).trans hd

/-- Termination measure carrier for `runPackedLoop` over pre-scaled `pcByte`. -/
public structure PackByteCfg (P : Prog) where
  pcByte : USize
  hi : ByteArray
  mem : ByteArray
  bank : CallBank
  h : PackHaltsByte P pcByte hi mem bank

/-- Well-founded descent relation on `PackByteCfg`: every `n`-step `VM.SafeHaltsIn` witness of `b`
admits some strictly smaller `m < n`-step witness of `a`. -/
@[expose] public def PackLtByte (P : Prog) (a b : PackByteCfg P) : Prop :=
  ∀ (pcB : USize) (n : Nat) (sB : VM.State),
    b.pcByte = pcB * 8 →
    VM.SafeHaltsIn P n sB →
    PackStateRel P sB ⟨pcB, b.hi, b.mem, b.bank⟩ →
    ∃ (pcA : USize) (m : Nat) (sA : VM.State),
      a.pcByte = pcA * 8 ∧ m < n ∧
      VM.SafeHaltsIn P m sA ∧
      PackStateRel P sA ⟨pcA, a.hi, a.mem, a.bank⟩

private theorem packLtByte_acc_of_nat (P : Prog) :
    ∀ (n : Nat) (x : PackByteCfg P) (pc : USize) (s : VM.State),
      x.pcByte = pc * 8 → VM.SafeHaltsIn P n s →
      PackStateRel P s ⟨pc, x.hi, x.mem, x.bank⟩ → Acc (PackLtByte P) x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x pc s hpc hn hsr
    refine Acc.intro x fun y hy => ?_
    obtain ⟨pcY, m, sY, hpcY, hlt, hm, hsrY⟩ := hy pc n s hpc hn hsr
    exact ih m hlt y pcY sY hpcY hm hsrY

public theorem packLtByte_wf (P : Prog) : WellFounded (PackLtByte P) :=
  ⟨fun x => by
    obtain ⟨pc, n, hpc, s, hn, hsr⟩ := x.h
    exact packLtByte_acc_of_nat P n x pc s hpc hn hsr⟩

public instance instPackByteCfgWF {P : Prog} : WellFoundedRelation (PackByteCfg P) :=
  ⟨PackLtByte P, packLtByte_wf P⟩

/-- Unified semantic step specification for `stepPacked` on pre-scaled byte PC `pcByte`
(handles 1-op base, 2/3-op superops, `call`/`ret`, `cold`, and `StdKernel`). -/
@[expose] public def PackStepSpec (P : Prog) (pcByte : USize) (hi mem : ByteArray)
    (bank : CallBank) (out : BankOut) : Prop :=
  ∀ (pc : USize) (n : Nat) (s : VM.State),
    pcByte = pc * 8 →
    (hn : VM.SafeHaltsIn P n s) →
    PackStateRel P s ⟨pc, hi, mem, bank⟩ →
    match out with
    | .done rs mem' =>
      (rs, mem') = VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩ ∧
      mem'.size = mem.size
    | .next pcByte' hi' mem' bank' =>
      ∃ (pc' : USize) (m : Nat) (s' : VM.State) (hm : VM.SafeHaltsIn P m s'),
        pcByte' = pc' * 8 ∧
        m < n ∧
        PackStateRel P s' ⟨pc', hi', mem', bank'⟩ ∧
        mem'.size = mem.size ∧
        VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m, hm⟩ =
          VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩

public theorem PackStepSpec.of_next {P : Prog} {pcByte : USize} {hi mem : ByteArray}
    {bank : CallBank} {pcByte' : USize} {hi' mem' : ByteArray} {bank' : CallBank}
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hspec : PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank')) :
    ∃ h' : PackHaltsByte P pcByte' hi' mem' bank',
      PackLtByte P ⟨pcByte', hi', mem', bank', h'⟩ ⟨pcByte, hi, mem, bank, hp⟩ := by
  have h' : PackHaltsByte P pcByte' hi' mem' bank' := by
    obtain ⟨pc, n, hpc, s, hn, hsr⟩ := hp
    obtain ⟨pc', m, s', hm, hpc', _, hsr', _, _⟩ := hspec pc n s hpc hn hsr
    exact ⟨pc', m, hpc', s', hm, hsr'⟩
  refine ⟨h', fun pcB n sB hpcB hn hsr => ?_⟩
  obtain ⟨pc', m, s', hm, hpc', hlt, hsr', _, _⟩ := hspec pcB n sB hpcB hn hsr
  exact ⟨pc', m, s', hpc', hlt, hm, hsr'⟩

private theorem runSafeSlow_done_eq {P : Prog} {s : VM.State} (hs : VM.SafeHalts P s)
    {rs : List UInt64} {mem : ByteArray}
    (hstep : VM.stepSafe P s hs.safeStep = .done rs mem) :
    VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs = (rs, mem) := by
  cases s with
  | mk pc hi mem0 stk rc =>
    conv => lhs; rw [VM.runSafeSlow]
    dsimp only
    split
    · next rs1 mem1 heq =>
      have h : VM.StepOut.done rs1 mem1 = .done rs mem := heq.symm.trans hstep
      cases h; rfl
    · next pc1 hi1 mem1 stk1 rc1 heq =>
      have h : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .done rs mem := heq.symm.trans hstep
      cases h

public theorem packedStepRel_to_packStepSpec {P : Prog} {c : BankCfg} {out : BankOut}
    (hrel : PackedStepRel P c out) :
    ∀ (n : Nat) (s : VM.State) (hn : VM.SafeHaltsIn P n s),
      PackStateRel P s c →
      match bankOutToByte out with
      | .done rs mem' =>
        (rs, mem') = VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩ ∧
        mem'.size = c.mem.size
      | .next pcByte' hi' mem' bank' =>
        ∃ (pc' : USize) (m : Nat) (s' : VM.State) (hm : VM.SafeHaltsIn P m s'),
          pcByte' = pc' * 8 ∧ m < n ∧
          PackStateRel P s' ⟨pc', hi', mem', bank'⟩ ∧
          mem'.size = c.mem.size ∧
          VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m, hm⟩ =
            VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩ := by
  induction hrel with
  | @one c0 hc0 out0 hstep =>
    intro n s hn hsr
    have hs := VM.SafeHalts.safeStep ⟨n, hn⟩
    obtain ⟨hc1, hmatch⟩ := stepBank_preserves_packStateRel hs hsr
    have hstep' : stepBank P c0 hc1 = out0 := hstep
    have hmsz := stepBank_mem_size P c0 hc0
    rw [hstep] at hmsz
    rw [hstep'] at hmatch
    cases out0 with
    | done rsB memB =>
      cases hA : VM.stepSafe P s hs with
      | next _ => rw [hA] at hmatch; exact False.elim hmatch
      | done rsA memA =>
        rw [hA] at hmatch
        dsimp only [bankOutToByte]
        rw [runSafeSlow_done_eq ⟨n, hn⟩ hA, hmatch.1, hmatch.2]
        rw [hmatch.2] at hmsz
        exact ⟨rfl, hmsz⟩
    | next pc' hi' mem' bank' =>
      cases hA : VM.stepSafe P s hs with
      | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
      | next s' =>
        rw [hA] at hmatch
        obtain ⟨m, rfl, hm⟩ := safeHaltsIn_step_pred hn hs hA
        dsimp only [bankOutToByte]
        exact ⟨pc', m, s', hm, pack_pc_shl3_u pc', Nat.lt_succ_self m, hmatch, hmsz,
          runSafeSlow_next_eq ⟨m + 1, hn⟩ ⟨m, hm⟩ hA⟩
  | @trans c0 c1 hc0 h1 out0 _ ih =>
    intro n s hn hsr
    have hs := VM.SafeHalts.safeStep ⟨n, hn⟩
    obtain ⟨hc1, hmatch⟩ := stepBank_preserves_packStateRel hs hsr
    have h1' : stepBank P c0 hc1 = .next c1.pc c1.hi c1.mem c1.bank := h1
    have hmsz1 : c1.mem.size = c0.mem.size := by
      have hm := stepBank_mem_size P c0 hc0
      rw [h1] at hm; exact hm
    rw [h1'] at hmatch
    cases hA : VM.stepSafe P s hs with
    | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
    | next s1 =>
      rw [hA] at hmatch
      obtain ⟨m1, rfl, hm1⟩ := safeHaltsIn_step_pred hn hs hA
      have hrun1 := runSafeSlow_next_eq ⟨m1 + 1, hn⟩ ⟨m1, hm1⟩ hA
      have hrest := ih m1 s1 hm1 hmatch
      cases out0 with
      | done rsB memB =>
        dsimp only [bankOutToByte] at hrest ⊢
        exact ⟨hrest.1.trans hrun1, hrest.2.trans hmsz1⟩
      | next pc' hi' mem' bank' =>
        dsimp only [bankOutToByte] at hrest ⊢
        obtain ⟨pc2, m2, s2, hm2, hpc2, hlt2, hsr2, hmsz2, hrun2⟩ := hrest
        exact ⟨pc2, m2, s2, hm2, hpc2, Nat.lt_trans hlt2 (Nat.lt_succ_self m1),
          hsr2, hmsz2.trans hmsz1, hrun2.trans hrun1⟩

/-- Bridge any byte-scaled `PackedStepRel` (1-step, 2-step, 3-step, or `n`-step) to
`PackStepSpec`. -/
public theorem PackStepSpec.of_packedStepRel {P : Prog} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} {outByte : BankOut}
    (hrel : ∀ (pc : USize), pcByte = pc * 8 → BankSafe P ⟨pc, hi, mem, bank⟩ →
      ∃ outUnscaled, outByte = bankOutToByte outUnscaled ∧
        PackedStepRel P ⟨pc, hi, mem, bank⟩ outUnscaled) :
    PackStepSpec P pcByte hi mem bank outByte := by
  intro pc n s hpc hn hsr
  have hc := (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe
  obtain ⟨outU, hsc, hp⟩ := hrel pc hpc hc
  rw [hsc]
  exact packedStepRel_to_packStepSpec hp n s hn hsr

/-- Proof-only invariant hiding `P` and `pp` behind `∃` so `stepPacked`,
`CallBank.execCallK*`, `CallBank.execRetK*`, and `runPackedLoop` take strictly `6` runtime C
arguments `(env, w, pcByte, hi, mem, bank)` with zero captured closure variables. -/
@[expose] public def PackLoopInv (env : PackEnv) (w : ByteArray)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank) : Prop :=
  ∃ (P : Prog) (pp : PackedProg), checkPacked P pp = true ∧
    env = mkPackEnv pp ∧
    w = pp.words ∧ PackHaltsByte P pcByte hi mem bank

/-- Well-founded termination carrier for `runPackedLoop` hiding `P` and `pp` in `Prop`. -/
public structure PackLoopCfg where
  env : PackEnv
  w : ByteArray
  pcByte : USize
  hi : ByteArray
  mem : ByteArray
  bank : CallBank
  inv : PackLoopInv env w pcByte hi mem bank

/-- Well-founded descent relation on `PackLoopCfg`: for any `(P, pp)` witnessing `b.inv`, every
`n`-step `VM.SafeHaltsIn P n` witness of `b` admits some strictly smaller `m < n`-step witness
of `a` under the same `(P, pp)`. -/
@[expose] public def PackLoopLt (a b : PackLoopCfg) : Prop :=
  ∀ (P : Prog) (pp : PackedProg), checkPacked P pp = true →
    b.env = mkPackEnv pp →
    b.w = pp.words →
    ∀ (pcB : USize) (n : Nat) (sB : VM.State),
      b.pcByte = pcB * 8 → VM.SafeHaltsIn P n sB →
      PackStateRel P sB ⟨pcB, b.hi, b.mem, b.bank⟩ →
      a.env = mkPackEnv pp ∧
      a.w = pp.words ∧
      ∃ (pcA : USize) (m : Nat) (sA : VM.State),
        a.pcByte = pcA * 8 ∧ m < n ∧
        VM.SafeHaltsIn P m sA ∧
        PackStateRel P sA ⟨pcA, a.hi, a.mem, a.bank⟩

private theorem packLoopLt_acc (P : Prog) (pp : PackedProg) (hchk : checkPacked P pp = true) :
    ∀ (n : Nat) (x : PackLoopCfg) (pc : USize) (s : VM.State),
      x.env = mkPackEnv pp →
      x.w = pp.words →
      x.pcByte = pc * 8 →
      VM.SafeHaltsIn P n s → PackStateRel P s ⟨pc, x.hi, x.mem, x.bank⟩ →
      Acc PackLoopLt x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x pc s henv hw hpc hn hsr
    refine Acc.intro x fun y hy => ?_
    obtain ⟨henvY, hwY, pcY, m, sY, hpcY, hlt, hm, hsrY⟩ :=
      hy P pp hchk henv hw pc n s hpc hn hsr
    exact ih m hlt y pcY sY henvY hwY hpcY hm hsrY

public theorem packLoopLt_wf : WellFounded PackLoopLt :=
  ⟨fun x => by
    obtain ⟨P, pp, hchk, henv, hw, ⟨pc, n, hpc, s, hn, hsr⟩⟩ := x.inv
    exact packLoopLt_acc P pp hchk n x pc s henv hw hpc hn hsr⟩

public instance instPackLoopCfgWF : WellFoundedRelation PackLoopCfg :=
  ⟨PackLoopLt, packLoopLt_wf⟩

public theorem packLoopLt_of_pc_eq {a : PackLoopCfg} {env : PackEnv} {w : ByteArray}
    {pc1 pc2 : USize} {hi mem : ByteArray} {bank : CallBank}
    {inv1 : PackLoopInv env w pc1 hi mem bank} {inv2 : PackLoopInv env w pc2 hi mem bank}
    (heq : pc1 = pc2)
    (hlt : PackLoopLt a ⟨env, w, pc1, hi, mem, bank, inv1⟩) :
    PackLoopLt a ⟨env, w, pc2, hi, mem, bank, inv2⟩ := by
  subst heq; exact hlt

public theorem instrSafe_congr_fns {P1 P2 : Prog} (hfns : P1.fns = P2.fns)
    (hct : P1.callTables = P2.callTables)
    {s : VM.State} {ins : Instr} (h : VM.InstrSafe P1 s ins) : VM.InstrSafe P2 s ins := by
  cases ins <;> first
    | exact h
    | (dsimp only [VM.InstrSafe] at h ⊢; rw [← hfns]; exact h)
    | (dsimp only [VM.InstrSafe] at h ⊢; rw [← hfns, ← hct]; exact h)

public theorem stepSafeAux_congr_prog {P1 P2 : Prog} {pc : USize} {hi mem : ByteArray}
    {ins : Instr} (hcr : isCallOrRet ins = false)
    (h1 : VM.InstrSafe P1 ⟨pc, hi, mem, [], 0⟩ ins)
    (h2 : VM.InstrSafe P2 ⟨pc, hi, mem, [], 0⟩ ins)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) :
    VM.stepSafeAux P1 P1.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun h => Bool.noConfusion h) ins h1 =
    VM.stepSafeAux P2 P2.fns rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun h => Bool.noConfusion h) ins h2 := by
  cases ins <;> first | rfl | (simp [isCallOrRet] at hcr) | (exact False.elim h1)

public theorem stepBankAux_congr_prog {P1 P2 : Prog} {fns : Array FnInfo}
    (h1 : fns = P1.fns) (h2 : fns = P2.fns)
    {ct : Array (Array UInt32)} (hct1 : ct = P1.callTables) (hct2 : ct = P2.callTables)
    {fsb : Array UInt32} (hfsb1 : fsb = P1.fnStackBytes) (hfsb2 : fsb = P2.fnStackBytes)
    {roB : UInt64} (hro1 : roB = P1.roBase) (hro2 : roB = P2.roBase)
    (pc : USize) (hi mem : ByteArray) (bank : CallBank)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size) (hbank : CallBankOk bank)
    (ins : Instr)
    (hs1 : VM.InstrSafe P1 ⟨pc, hi, mem, bank.toStack, bank.retCount⟩ ins)
    (hs2 : VM.InstrSafe P2 ⟨pc, hi, mem, bank.toStack, bank.retCount⟩ ins) :
    stepBankAux P1 fns h1 ct hct1 fsb hfsb1 roB hro1 pc hi mem bank hmem hhi hbank ins hs1 =
    stepBankAux P2 fns h2 ct hct2 fsb hfsb2 roB hro2 pc hi mem bank hmem hhi hbank ins hs2 := by
  unfold stepBankAux
  split
  · next hcr =>
    dsimp only
    apply congrArg (BankOut.ofLoopOut bank)
    cases ins <;> first | rfl | (simp [isCallOrRet] at hcr) | (exact False.elim hs1)
  · cases ins <;> first | rfl | (simp [isCallOrRet] at *)

public theorem packLoopInv_props {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank) :
    mem.size < USize.size ∧ hi.size < USize.size ∧ CallBankOk bank ∧
    w.size < packWordsLimit ∧ pcByte.toNat + 8 ≤ w.size := by
  obtain ⟨P, pp, hchk, _, hw, hp⟩ := inv
  have hm := (checkPacked_sound hchk).1
  have hs := packHaltsByte_bankSafe hm hp
  have hpcB := packHaltsByte_pcByte hm hp
  have hpc : (pcByte >>> 3).toNat < P.code.size := hs.hpc
  exact ⟨hs.hmem, hs.hhi, hs.hbank, hw ▸ checkMeta_words_lt hm, by
    rw [hpcB, hw, pack_pc_mul8_toNat hm hpc, checkMeta_words_size hm]; omega⟩

public theorem packLoopInv_step2 {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank) :
    env.step2 = 8 := by
  obtain ⟨_, _, _, henv, _, _⟩ := inv; subst henv; rfl

public theorem packLoopInv_stackActive {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank) :
    env.stackActive = !env.fnStackBytes.isEmpty := by
  obtain ⟨_, _, _, henv, _, _⟩ := inv; subst henv; rfl

public theorem packLoopInv_decBase {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    {hf : pcByte.toNat + 8 ≤ w.size} {hz : w.size < packWordsLimit}
    {op : UInt8} (hOp : pb0 w hf = op) (hns : superDescOfOp? op = none) :
    ∃ ins, decodeWord w env.consts env.cold pcByte hf hz = some ins ∧
      VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0, 0⟩
        ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩ ins := by
  obtain ⟨P, pp, hchk, henv, hw, hp⟩ := inv
  have hm := (checkPacked_sound hchk).1
  have hs := packHaltsByte_bankSafe hm hp
  have hpcB := packHaltsByte_pcByte hm hp
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hct : env.callTables = P.callTables := henv ▸ checkMeta_callTables_eq hm
  have hdec : decodeWord w env.consts env.cold pcByte hf hz =
      some (P.code.uget (pcByte >>> 3) hs.hpc) := by
    subst henv; exact decodeBase_of_op_byte hchk hw hs.hpc hpcB hf hOp hns
  exact ⟨P.code.uget (pcByte >>> 3) hs.hpc, hdec, instrSafe_congr_fns hfns.symm hct.symm hs.hins⟩

public theorem packLoopInv_step_next {env : PackEnv} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} {pcByte' : USize} {hi' mem' : ByteArray}
    {bank' : CallBank} (inv : PackLoopInv env w pcByte hi mem bank)
    (hspec : ∀ (P : Prog) (pp : PackedProg), checkPacked P pp = true →
      env = mkPackEnv pp → w = pp.words →
      PackHaltsByte P pcByte hi mem bank →
      PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank')) :
    ∃ inv' : PackLoopInv env w pcByte' hi' mem' bank',
      PackLoopLt ⟨env, w, pcByte', hi', mem', bank', inv'⟩
        ⟨env, w, pcByte, hi, mem, bank, inv⟩ := by
  have inv' : PackLoopInv env w pcByte' hi' mem' bank' := by
    obtain ⟨P, pp, hchk, henv, hw, hp⟩ := inv
    exact ⟨P, pp, hchk, henv, hw, (PackStepSpec.of_next hp (hspec P pp hchk henv hw hp)).1⟩
  refine ⟨inv', fun P pp hchk henv hw pcB n sB hpcB hn hsr => ?_⟩
  have hp : PackHaltsByte P pcByte hi mem bank := ⟨pcB, n, hpcB, sB, hn, hsr⟩
  obtain ⟨pc', m, s', hm, hpc', hlt, hsr', _, _⟩ :=
    hspec P pp hchk henv hw hp pcB n sB hpcB hn hsr
  exact ⟨henv, hw, pc', m, s', hpc', hlt, hm, hsr'⟩

/-- Unified step specification over `PackOut`: identical to `PackStepSpec` on `.done`/`.next`,
and records `pcNext = pcByte + 8` plus the opcode witness (`70` / `68` / `130` / `255`) on
`.doCall` / `.doRet` / `.doKernel` / `.doCold`. -/
@[expose] public def PackStepOutSpec (P : Prog) (w : ByteArray) (pcByte : USize)
    (hi mem : ByteArray) (bank : CallBank) : PackOut → Prop
  | .done rs mem' => PackStepSpec P pcByte hi mem bank (.done rs mem')
  | .next pcByte' hi' mem' bank' => PackStepSpec P pcByte hi mem bank (.next pcByte' hi' mem' bank')
  | .doCall pcNext => pcNext = pcByte + 8 ∧ ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 70
  | .doCallTable pcNext =>
    pcNext = pcByte + 8 ∧ ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = callTableOpcode
  | .doRet pcNext => pcNext = pcByte + 8 ∧ ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 68
  | .doKernel pcNext =>
    pcNext = pcByte + 8 ∧ ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = stdKernelOpcode
  | .doCold pcNext => pcNext = pcByte + 8 ∧ ∃ hf : pcByte.toNat + 8 ≤ w.size, pb0 w hf = 255

public theorem PackStepOutSpec.of_bankOut {P : Prog} {w : ByteArray} {pcByte : USize}
    {hi mem : ByteArray} {bank : CallBank} {out : BankOut}
    (h : PackStepSpec P pcByte hi mem bank out) :
    PackStepOutSpec P w pcByte hi mem bank (PackOut.ofBankOut out) := by
  cases out <;> exact h

end LeanQbe.T.FastInterp
