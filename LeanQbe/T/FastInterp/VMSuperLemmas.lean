/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.FrameLemmas
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Superinstruction Concrete VM Refinement (`LeanQbe.T.FastInterp.VMSuperLemmas`)

Shared `Prog.closed` / `StateRel` / `StackRel` definitions and lock-step simulation proof
(`stepSafe_eq_dstep_super`) for all superinstruction constructors (`ld4x`, `st4x`, `ld1x`, `st1x`,
`ld8d`, `st8d`, `jeq`, `jne`, `jult`, `juge`, `jeqI`, `jneI`, `jtst`, `jntst`, `jvgt`, `jvge`,
`jsgt8`, `jslt8`, `incjlt`), factored out of `VMLemmas.lean` to keep every file `<= 1,500` LOC.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. Function Code-Range Closure (`Prog.closed`) & `Prog.wf` Helpers -/

/-- Instructions that never fall through to `pc + 1`. -/
@[expose] public def Instr.isTerminator : Instr → Bool
  | .jmp _ | .ret _ | .trap => true
  | _ => false

/-- Check that `fn`'s last instruction is a terminator (`jmp` / `ret` / `trap`), so sequential
execution cannot fall off the end of `[fn.entry, fn.entry + fn.codeLen)`. -/
@[expose] public def FnInfo.closed (code : Array Instr) (fn : FnInfo) : Bool :=
  match code[fn.entry.toNat + fn.codeLen.toNat - 1]? with
  | some ins => ins.isTerminator
  | none => false

/-- Decidable check that every function in `P` ends with a terminator. -/
@[expose] public def Prog.closed (P : Prog) : Bool :=
  P.fns.all (FnInfo.closed P.code)

public theorem array_all_mem {α : Type} {xs : Array α} {p : α → Bool}
    (h : xs.all p = true) {x : α} (hx : x ∈ xs.toList) : p x = true := by
  have hl : xs.toList.all p = true := by simpa [Array.all_toList] using h
  exact List.all_eq_true.mp hl x hx

public theorem prog_wf_fn_props {P : Prog} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) :
    P.code.size < 2 ^ 32 ∧
    0 < fn.codeLen.toNat ∧
    fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size ∧
    fn.arity.toNat ≤ fn.numSlots.toNat ∧
    wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true := by
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true] at hwf
  obtain ⟨⟨⟨⟨_, hcsz⟩, _⟩, _⟩, hall⟩ := hwf
  have hfn_wf := array_all_mem hall hfn
  simp only [Bool.and_eq_true] at hfn_wf
  obtain ⟨⟨⟨hlen, hbound⟩, har⟩, hwfr⟩ := hfn_wf
  exact ⟨decide_eq_true_eq.mp hcsz, decide_eq_true_eq.mp hlen,
    decide_eq_true_eq.mp hbound, decide_eq_true_eq.mp har, hwfr⟩

public theorem prog_closed_fn {P : Prog} {fn : FnInfo}
    (hclosed : P.closed = true) (hfn : fn ∈ P.fns.toList) :
    FnInfo.closed P.code fn = true :=
  array_all_mem hclosed hfn

public theorem wfRange_getElem {code : Array Instr} {fns : Array FnInfo} {fn : FnInfo} :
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

public theorem closed_next_in_range {P : Prog} {fn : FnInfo} {pc : Nat} {ins : Instr}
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

public theorem pc_add_one_toNat {P : Prog} {pc : USize}
    (hlt : pc.toNat < P.code.size) (hcsz : P.code.size < 2 ^ 32) :
    (pc + 1).toNat = pc.toNat + 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hlt1 : 1 < 2 ^ System.Platform.numBits := by omega
  have hltp : pc.toNat + 1 < 2 ^ System.Platform.numBits := by
    have hpc : pc.toNat < USize.size := pc.toBitVec.isLt
    omega
  have h1 : (1 : USize).toNat = 1 := by
    rw [USize.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt]
  simpa [USize.size] using hltp

/-! ## 2. `StackRel` and `StateRel` -/

/-- Lock-step relation between abstract call stack and concrete `VM.SavedFrame` stack,
indexed by the active callee's `retCount`. -/
@[expose] public def StackRel (P : Prog) : Nat → List AVM.SavedFrame → List VM.SavedFrame → Prop
  | _, [], [] => True
  | rCnt, as :: astk, cs :: cstk =>
    cs.pc.toNat = as.pc ∧
    cs.retCount.toNat = as.retCount ∧
    cs.retBase = as.retBase ∧
    ∃ fn ∈ P.fns.toList,
      FrameRel fn.numSlots as.frame cs.lo cs.hi ∧
      fn.entry.toNat ≤ as.pc ∧
      as.pc < fn.entry.toNat + fn.codeLen.toNat ∧
      as.retCount = fn.retCount.toNat ∧
      as.retBase.toNat + rCnt ≤ fn.numSlots.toNat ∧
      StackRel P as.retCount astk cstk
  | _, _, _ => False

/-- Lock-step state invariant relating `AVM.State` and `VM.State` at `base = 0`. -/
@[expose] public def StateRel (P : Prog) (a : AVM.State) (c : VM.State) : Prop :=
  P.closed = true ∧
  a.pc = c.pc.toNat ∧
  c.mem.size < USize.size ∧
  MemRefines c.mem a.mem ∧
  a.retCount = c.retCount.toNat ∧
  (∃ fn ∈ P.fns.toList,
    FrameRel fn.numSlots a.frame c.lo c.hi ∧
    fn.entry.toNat ≤ a.pc ∧
    a.pc < fn.entry.toNat + fn.codeLen.toNat ∧
    a.retCount = fn.retCount.toNat) ∧
  StackRel P a.retCount a.stk c.stk

/-! ## 3. Shared Step-Preservation Helpers -/

public theorem stateRel_next_frame {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList)
    (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {d : Slot} (hd : d.toNat < fn.numSlots.toNat) (v : UInt64)
    (hslot : Frame.SlotOk c.hi d) (hhi : c.hi.size < USize.size) :
    let p := Frame.set c.lo c.hi d v hslot hhi
    StateRel P
      { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v }
      ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩ := by
  obtain ⟨hclosed, hapc, hmem, href, har, _, hstk⟩ := hrel
  have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
  have hpc_lt : c.pc.toNat < P.code.size := by omega
  have hpc1 := pc_add_one_toNat hpc_lt hcsz
  have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget hnot
  refine ⟨hclosed, ?_, hmem, href, har, ?_, hstk⟩
  · dsimp only; rw [hpc1, hapc]
  · refine ⟨fn, hfn, hfr.set hd v hslot hhi, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩

public theorem addr_toUSize_toNat {addr : UInt64} {sz k : Nat}
    (hk : 1 ≤ k) (hfit : addr.toBitVec.toNat + k ≤ sz) (hsz : sz < USize.size) :
    addr.toUSize.toNat = addr.toBitVec.toNat ∧
    addr.toUSize.toNat + (k - 1) < sz := by
  have h1 : addr.toNat = addr.toBitVec.toNat := rfl
  have hlt : addr.toNat < USize.size := by omega
  have hto : addr.toUSize.toNat = addr.toNat := by
    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt hlt]
  exact ⟨hto.trans h1, by omega⟩

public theorem memLoad_bytes_spec {c_mem : ByteArray} {m : Mem 64} {k : Nat}
    {addr mask v : UInt64} (hk : 1 ≤ k) (hmem : c_mem.size < USize.size)
    (href : MemRefines c_mem m)
    (hload : AVM.memLoad m k false addr mask = some v) :
    ∃ bs, m.loadBytes addr.toBitVec k = some bs ∧
      addr.toBitVec.toNat + k ≤ c_mem.size ∧
      v = UInt64.ofNat (Nat.ofBytes bs) &&& mask := by
  unfold AVM.memLoad at hload
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at hload
  obtain ⟨i, hi, rfl⟩ := hload
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, rfl⟩ := hi
  have hfit := (memRefines_loadBytes href hmem hk hbs).1
  refine ⟨bs, hbs, hfit, ?_⟩
  rw [int_ofBytes_eq_nat_ofBytes]
  rfl

public theorem u64_ofBitVec_toBitVec (x : UInt64) : UInt64.ofBitVec x.toBitVec = x := rfl

public theorem int_toBytes_natCast' (n k : Nat) :
    Int.toBytes n (k : Int) = Nat.toBytes n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Int.toBytes, Nat.toBytes, Int.take, Nat.take]
    have hmod : ((k : Int) % (2 : Int) ^ 8).toNat = k % 2 ^ 8 := by
      rw [show (2 : Int) ^ 8 = ((2 ^ 8 : Nat) : Int) by decide, ← Int.natCast_emod]; rfl
    have hdiv : (k : Int) / 256 = ((k / 256 : Nat) : Int) := rfl
    rw [hmod, hdiv, ih (k / 256)]

public theorem stateRel_next_store {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {k : Nat} (hk : 1 ≤ k) {addr vv : UInt64} {oldBs : List UInt8}
    (hload : a.mem.loadBytes addr.toBitVec k = some oldBs)
    {mem' : ByteArray}
    (hmem'_sz : mem'.size = c.mem.size)
    (hmem'_list : mem'.data.toList =
      c.mem.data.toList.take addr.toBitVec.toNat ++ Nat.toBytes k vv.toNat ++
        c.mem.data.toList.drop (addr.toBitVec.toNat + k)) :
    StateRel P
      { a with
        pc := a.pc + 1
        mem := a.mem.storeBytes addr.toBitVec (Nat.toBytes k vv.toNat) }
      ⟨c.pc + 1, c.lo, c.hi, mem', c.stk, c.retCount⟩ := by
  obtain ⟨hclosed, hapc, hmem, href, har, _, hstk⟩ := hrel
  have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
  have hpc_lt : c.pc.toNat < P.code.size := by omega
  have hpc1 := pc_add_one_toNat hpc_lt hcsz
  have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget hnot
  have href' :=
    memRefines_storeBytes href hmem hk hload (Nat.toBytes_length k _) hmem'_sz hmem'_list
  refine ⟨hclosed, ?_, hmem'_sz ▸ hmem, href', har, ?_, hstk⟩
  · dsimp only; rw [hpc1, hapc]
  · exact ⟨fn, hfn, hfr, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩

public theorem stepSafe_at {P : Prog} {s : VM.State} {hs : VM.SafeStep P s}
    {ins : Instr} (h : P.code.uget s.pc hs.hpc = ins) :
    VM.stepSafe P s hs = VM.stepSafeAux P s hs.hmem hs.hhi ins (h ▸ hs.hins) := by
  have helper : ∀ (x : Instr) (hx : VM.InstrSafe P s x) (hx_eq : x = ins),
      VM.stepSafeAux P s hs.hmem hs.hhi x hx =
        VM.stepSafeAux P s hs.hmem hs.hhi ins (hx_eq ▸ hx) := by
    rintro _ _ rfl; rfl
  exact helper _ hs.hins h

/-! ## 4. Superinstruction Simulation Helpers -/

private theorem u64_shl_zero (x : UInt64) : x <<< 0 = x := by
  apply UInt64.eq_of_toBitVec_eq
  simp

private theorem ld1_lt_256 (mem : ByteArray) (off : USize) (h : off.toNat < mem.size) :
    (ld1 mem off h).toNat < 256 := by
  unfold ld1
  simpa using (mem.uget off h).toBitVec.isLt

private theorem u64_and_ff_of_lt_256 {v : UInt64} (hv : v.toNat < 256) :
    v &&& 0xff = v := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, show (0xff : UInt64).toNat = 255 from rfl,
    show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hv]

private theorem isSgt8_of_lt_256 {v : UInt64} (hv : v.toNat < 256) :
    isSgt8 v = decide (v - 1 < 0x7f) := by
  unfold isSgt8
  rw [u64_and_ff_of_lt_256 hv]

private theorem stateRel_branch {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    (cond : Bool) (tgt : UInt32) (htgt : tgtInRange fn tgt = true) :
    StateRel P
      { a with pc := if cond then tgt.toNat else a.pc + 1 }
      ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩ := by
  unfold tgtInRange at htgt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htgt
  obtain ⟨hclosed, hapc, hmem, href, har, _, hstk⟩ := hrel
  have ⟨hcsz, hlen, _, _, _⟩ := prog_wf_fn_props hwf hfn
  have hpc_lt : c.pc.toNat < P.code.size := by omega
  have hpc1 := pc_add_one_toNat hpc_lt hcsz
  have hnext := closed_next_in_range (prog_closed_fn hclosed hfn) hlen hle hlt hget hnot
  cases cond <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨hclosed, ?_, hmem, href, har, ?_, hstk⟩
    · dsimp only; rw [hpc1, hapc]
    · exact ⟨fn, hfn, hfr, Nat.le_trans hle (Nat.le_succ _), hnext, hr⟩
  · refine ⟨hclosed, (VM.u32_toUSize_toNat tgt).symm, hmem, href, har, ?_, hstk⟩
    exact ⟨fn, hfn, hfr, htgt.1, htgt.2, hr⟩

private theorem sim_ld_addr_k {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hrel : StateRel P a c) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    {k : Nat} (hk : 1 ≤ k) {d : Slot} {addr mask : UInt64}
    (hd : d.toNat < fn.numSlots.toNat)
    (hnottrap : (match AVM.memLoad a.mem k false addr mask with
      | none => AVM.StepResult.trap
      | some v => .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v }) ≠ .trap) :
    ∃ (_hdOk : Frame.SlotOk c.hi d) (bs : List UInt8),
      a.mem.loadBytes addr.toBitVec k = some bs ∧
      addr.toUSize.toNat + (k - 1) < c.mem.size ∧
      (match AVM.memLoad a.mem k false addr mask with
        | none => AVM.StepResult.trap
        | some v => .next { a with pc := a.pc + 1, frame := AVM.frameSet a.frame d v }) =
        .next { a with
          pc := a.pc + 1
          frame := AVM.frameSet a.frame d (UInt64.ofNat (Nat.ofBytes bs) &&& mask) } := by
  have hdOk := hfr.slotOk hd
  have hmem := hrel.2.2.1; have href := hrel.2.2.2.1
  cases hm : AVM.memLoad a.mem k false addr mask with
  | none => simp [hm] at hnottrap
  | some v =>
    obtain ⟨bs, hbs, hfit, hv⟩ := memLoad_bytes_spec hk hmem href hm
    have hadr := addr_toUSize_toNat hk hfit hmem
    exact ⟨hdOk, bs, hbs, hadr.2, by simp [hv]⟩

private theorem sim_st_addr_prep {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hrel : StateRel P a c) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    {k : Nat} (hk : 1 ≤ k) {slotV : Slot} {addr : UInt64}
    (hv : slotV.toNat < fn.numSlots.toNat)
    (hnottrap : (let vv := AVM.frameGet a.frame slotV
      match AVM.memStore a.mem k addr vv with
      | none => AVM.StepResult.trap
      | some m' => .next { a with pc := a.pc + 1, mem := m' }) ≠ .trap) :
    ∃ (hvOk : Frame.SlotOk c.hi slotV) (oldBs : List UInt8),
      let vv := Frame.get c.lo c.hi slotV hvOk hfr.hi_lt_usize
      a.mem.loadBytes addr.toBitVec k = some oldBs ∧
      addr.toUSize.toNat + (k - 1) < c.mem.size ∧
      (let vv' := AVM.frameGet a.frame slotV
       match AVM.memStore a.mem k addr vv' with
       | none => AVM.StepResult.trap
       | some m' => .next { a with pc := a.pc + 1, mem := m' }) =
        .next { a with
          pc := a.pc + 1
          mem := a.mem.storeBytes addr.toBitVec (Nat.toBytes k vv.toNat) } := by
  have hvOk := hfr.slotOk hv
  have hmem := hrel.2.2.1; have href := hrel.2.2.2.1
  dsimp only at hnottrap ⊢
  rw [← hfr.get hv hvOk hfr.hi_lt_usize] at hnottrap ⊢
  unfold AVM.memStore at hnottrap ⊢
  cases hi : a.mem.loadInt addr.toBitVec k with
  | none => simp [hi] at hnottrap
  | some _ =>
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
    obtain ⟨oldBs, hload, -⟩ := hi
    have hfit := (memRefines_loadBytes href hmem hk hload).1
    have hadr := addr_toUSize_toNat hk hfit hmem
    refine ⟨hvOk, oldBs, hload, hadr.2, ?_⟩
    dsimp only
    rw [mem_storeInt_def, int_toBytes_natCast']

private theorem sim_st_addr_finish {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat)
    {ins : Instr} (hget : P.code[a.pc]? = some ins) (hnot : ins.isTerminator = false)
    {k : Nat} (hk : 1 ≤ k) {addr vv : UInt64} {oldBs : List UInt8}
    (hload : a.mem.loadBytes addr.toBitVec k = some oldBs)
    {mem' : ByteArray} (hspec : mem' = stKSpec k c.mem addr.toUSize.toNat vv) :
    StateRel P
      { a with
        pc := a.pc + 1
        mem := a.mem.storeBytes addr.toBitVec (Nat.toBytes k vv.toNat) }
      ⟨c.pc + 1, c.lo, c.hi, mem', c.stk, c.retCount⟩ := by
  have hmem := hrel.2.2.1; have href := hrel.2.2.2.1
  have hadr := addr_toUSize_toNat hk (memRefines_loadBytes href hmem hk hload).1 hmem
  rw [hadr.1] at hspec
  have hsz : mem'.size = c.mem.size := by rw [hspec]; exact writeBytesNatIn_size ..
  have hlist : mem'.data.toList =
      c.mem.data.toList.take addr.toBitVec.toNat ++ Nat.toBytes k vv.toNat ++
        c.mem.data.toList.drop (addr.toBitVec.toNat + k) := by
    rw [hspec]
    exact writeBytesNatIn_data_toList c.mem addr.toBitVec.toNat k vv.toNat
      (memRefines_loadBytes href hmem hk hload).1
  exact stateRel_next_store hwf hrel hfn hfr hle hlt hr hget hnot hk hload hsz hlist

/-! ## 5. Superinstruction Dispatch (`stepSafe_eq_dstep_super`) -/

/-- Simulation bridge for all superinstruction constructors. -/
public theorem stepSafe_eq_dstep_super {P : Prog} {a : AVM.State} {c : VM.State} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hrel : StateRel P a c)
    (hfn : fn ∈ P.fns.toList) (hfr : FrameRel fn.numSlots a.frame c.lo c.hi)
    (hle : fn.entry.toNat ≤ a.pc) (hlt : a.pc < fn.entry.toNat + fn.codeLen.toNat)
    (hr : a.retCount = fn.retCount.toNat) (ins : Instr)
    (hget : P.code[a.pc]? = some ins) (hins_wf : ins.wf P.fns fn = true)
    (hnottrap : AVM.dstep P ins.sem a ≠ .trap)
    (hcase : match ins with
      | .ld4x .. | .st4x .. | .ld1x .. | .st1x .. | .ld8d .. | .st8d ..
      | .jeq .. | .jne .. | .jult .. | .juge ..
      | .jeqI .. | .jneI .. | .jtst .. | .jntst ..
      | .jvgt .. | .jvge .. | .jsgt8 .. | .jslt8 .. | .incjlt .. => True
      | _ => False) :
    ∃ (hs : VM.SafeStep P c), P.code.uget c.pc hs.hpc = ins ∧ ∃ a' c',
      AVM.dstep P (P.code.uget c.pc hs.hpc).sem a = .next a' ∧
      VM.stepSafe P c hs = .next c' ∧ StateRel P a' c' := by
  have ⟨_, _, _, _, _⟩ := prog_wf_fn_props hwf hfn
  have hpc : c.pc.toNat < P.code.size := by have := hrel.2.1; omega
  have h_uget : P.code.uget c.pc hpc = ins := by
    have := Array.getElem?_eq_some_iff.mp hget
    simpa [Array.uget, ← hrel.2.1] using this.2
  have hmem := hrel.2.2.1; have href := hrel.2.2.2.1; have hhi := hfr.hi_lt_usize
  cases ins <;> (simp only at hcase hins_wf; try exact False.elim hcase)
  all_goals unfold Instr.wf at hins_wf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hins_wf
  case ld4x d sb si disp m =>
    have hbOk := hfr.slotOk hins_wf.1.2; have hiOk := hfr.slotOk hins_wf.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.2 hbOk hhi, ← hfr.get hins_wf.2 hiOk hhi] at hnottrap
    obtain ⟨hdOk, bs, hbs, hfit, hstep⟩ := sim_ld_addr_k hrel hfr (by decide) hins_wf.1.1 hnottrap
    let addr := Frame.get c.lo c.hi sb hbOk hhi + (Frame.get c.lo c.hi si hiOk hhi <<< 2) + disp
    have hld := ld4_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hfit)
    simp only [u64_ofBitVec_toBitVec] at hld
    let vv := ld4 c.mem addr.toUSize hfit hmem &&& m
    let p := Frame.set c.lo c.hi d vv hdOk hhi
    let hs : VM.SafeStep P c :=
      ⟨hpc, hmem, hhi, by rw [h_uget]; exact ⟨hdOk, hbOk, hiOk, fun _ _ _ => hfit⟩⟩
    refine ⟨hs, h_uget, _, ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
         rw [← hfr.get hins_wf.1.2 hbOk hhi, ← hfr.get hins_wf.2 hiOk hhi]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [Frame.withSet_eq],
      by rw [← hld]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1
           vv hdOk hhi⟩
  case st4x sv sb si disp =>
    have hbOk := hfr.slotOk hins_wf.1.2; have hiOk := hfr.slotOk hins_wf.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.2 hbOk hhi, ← hfr.get hins_wf.2 hiOk hhi] at hnottrap
    obtain ⟨hvOk, oldBs, hload, hfit, hstep⟩ :=
      sim_st_addr_prep hrel hfr (by decide) hins_wf.1.1 hnottrap
    let hs : VM.SafeStep P c :=
      ⟨hpc, hmem, hhi, by rw [h_uget]; exact ⟨hvOk, hbOk, hiOk, fun _ _ _ => hfit⟩⟩
    refine ⟨hs, h_uget, _, _,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
         rw [← hfr.get hins_wf.1.2 hbOk hhi, ← hfr.get hins_wf.2 hiOk hhi]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      sim_st_addr_finish hwf hrel hfn hfr hle hlt hr hget rfl (by decide) hload
        (st4_eq_spec ..)⟩
  case ld1x d sb si disp m =>
    have hbOk := hfr.slotOk hins_wf.1.2; have hiOk := hfr.slotOk hins_wf.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.2 hbOk hhi, ← hfr.get hins_wf.2 hiOk hhi, u64_shl_zero] at hnottrap
    obtain ⟨hdOk, bs, hbs, hfit, hstep⟩ := sim_ld_addr_k hrel hfr (by decide) hins_wf.1.1 hnottrap
    let addr := Frame.get c.lo c.hi sb hbOk hhi + Frame.get c.lo c.hi si hiOk hhi + disp
    have hld := ld1_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hfit)
    simp only [u64_ofBitVec_toBitVec] at hld
    let vv := ld1 c.mem addr.toUSize hfit &&& m
    let p := Frame.set c.lo c.hi d vv hdOk hhi
    let hs : VM.SafeStep P c :=
      ⟨hpc, hmem, hhi, by rw [h_uget]; exact ⟨hdOk, hbOk, hiOk, fun _ _ _ => hfit⟩⟩
    refine ⟨hs, h_uget, _, ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
         rw [← hfr.get hins_wf.1.2 hbOk hhi, ← hfr.get hins_wf.2 hiOk hhi, u64_shl_zero]
         exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [Frame.withSet_eq],
      by rw [← hld]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1.1
           vv hdOk hhi⟩
  case st1x sv sb si disp =>
    have hbOk := hfr.slotOk hins_wf.1.2; have hiOk := hfr.slotOk hins_wf.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.2 hbOk hhi, ← hfr.get hins_wf.2 hiOk hhi, u64_shl_zero] at hnottrap
    obtain ⟨hvOk, oldBs, hload, hfit, hstep⟩ :=
      sim_st_addr_prep hrel hfr (by decide) hins_wf.1.1 hnottrap
    let hs : VM.SafeStep P c :=
      ⟨hpc, hmem, hhi, by rw [h_uget]; exact ⟨hvOk, hbOk, hiOk, fun _ _ _ => hfit⟩⟩
    refine ⟨hs, h_uget, _, _,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
         rw [← hfr.get hins_wf.1.2 hbOk hhi, ← hfr.get hins_wf.2 hiOk hhi, u64_shl_zero]
         exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      sim_st_addr_finish hwf hrel hfn hfr hle hlt hr hget rfl (by decide) hload
        (st1_eq_spec ..)⟩
  case ld8d d sb disp m =>
    have hbOk := hfr.slotOk hins_wf.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.2 hbOk hhi] at hnottrap
    obtain ⟨hdOk, bs, hbs, hfit, hstep⟩ := sim_ld_addr_k hrel hfr (by decide) hins_wf.1 hnottrap
    let addr := Frame.get c.lo c.hi sb hbOk hhi + disp
    have hld := ld8_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hfit)
    simp only [u64_ofBitVec_toBitVec] at hld
    let vv := ld8 c.mem addr.toUSize hfit hmem &&& m
    let p := Frame.set c.lo c.hi d vv hdOk hhi
    let hs : VM.SafeStep P c :=
      ⟨hpc, hmem, hhi, by rw [h_uget]; exact ⟨hdOk, hbOk, fun _ _ => hfit⟩⟩
    refine ⟨hs, h_uget, _, ⟨c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
         rw [← hfr.get hins_wf.2 hbOk hhi]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rw [Frame.withSet_eq],
      by rw [← hld]; exact stateRel_next_frame hwf hrel hfn hfr hle hlt hr hget rfl hins_wf.1
           vv hdOk hhi⟩
  case st8d sv sb disp =>
    have hbOk := hfr.slotOk hins_wf.2
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.2 hbOk hhi] at hnottrap
    obtain ⟨hvOk, oldBs, hload, hfit, hstep⟩ :=
      sim_st_addr_prep hrel hfr (by decide) hins_wf.1 hnottrap
    let hs : VM.SafeStep P c :=
      ⟨hpc, hmem, hhi, by rw [h_uget]; exact ⟨hvOk, hbOk, fun _ _ => hfit⟩⟩
    refine ⟨hs, h_uget, _, _,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
         rw [← hfr.get hins_wf.2 hbOk hhi]; exact hstep,
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      sim_st_addr_finish hwf hrel hfn hfr hle hlt hr hget rfl (by decide) hload
        (st8_eq_spec ..)⟩
  case jeq sa sb tgt =>
    have haOk := hfr.slotOk hins_wf.1.1; have hbOk := hfr.slotOk hins_wf.1.2
    let cond := Frame.get c.lo c.hi sa haOk hhi == Frame.get c.lo c.hi sb hbOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨haOk, hbOk⟩⟩, h_uget,
      { a with pc := if cond then tgt.toNat else a.pc + 1 },
      ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
         rw [← hfr.get hins_wf.1.1 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi],
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case jne sa sb tgt =>
    have haOk := hfr.slotOk hins_wf.1.1; have hbOk := hfr.slotOk hins_wf.1.2
    let cond := Frame.get c.lo c.hi sa haOk hhi != Frame.get c.lo c.hi sb hbOk hhi
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨haOk, hbOk⟩⟩, h_uget,
      { a with pc := if cond then tgt.toNat else a.pc + 1 },
      ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
         rw [← hfr.get hins_wf.1.1 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi],
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case jult sa sb tgt =>
    have haOk := hfr.slotOk hins_wf.1.1; have hbOk := hfr.slotOk hins_wf.1.2
    let cond : Bool := decide (Frame.get c.lo c.hi sa haOk hhi < Frame.get c.lo c.hi sb hbOk hhi)
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨haOk, hbOk⟩⟩, h_uget,
      { a with pc := if cond then tgt.toNat else a.pc + 1 },
      ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
         rw [← hfr.get hins_wf.1.1 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi],
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; simp [cond],
      stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case juge sa sb tgt =>
    have haOk := hfr.slotOk hins_wf.1.1; have hbOk := hfr.slotOk hins_wf.1.2
    let cond : Bool := decide (Frame.get c.lo c.hi sb hbOk hhi ≤ Frame.get c.lo c.hi sa haOk hhi)
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨haOk, hbOk⟩⟩, h_uget,
      { a with pc := if cond then tgt.toNat else a.pc + 1 },
      ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
         rw [← hfr.get hins_wf.1.1 haOk hhi, ← hfr.get hins_wf.1.2 hbOk hhi],
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; simp [cond],
      stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case jeqI sa imm tgt =>
    have haOk := hfr.slotOk hins_wf.1
    let cond := Frame.get c.lo c.hi sa haOk hhi == imm
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ haOk⟩, h_uget,
      { a with pc := if cond then tgt.toNat else a.pc + 1 },
      ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only; rw [← hfr.get hins_wf.1 haOk hhi],
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case jneI sa imm tgt =>
    have haOk := hfr.slotOk hins_wf.1
    let cond := Frame.get c.lo c.hi sa haOk hhi != imm
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ haOk⟩, h_uget,
      { a with pc := if cond then tgt.toNat else a.pc + 1 },
      ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only; rw [← hfr.get hins_wf.1 haOk hhi],
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case jtst sa imm tgt =>
    have haOk := hfr.slotOk hins_wf.1
    let cond := (Frame.get c.lo c.hi sa haOk hhi &&& imm) != 0
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ haOk⟩, h_uget,
      { a with pc := if cond then tgt.toNat else a.pc + 1 },
      ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only; rw [← hfr.get hins_wf.1 haOk hhi],
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case jntst sa imm tgt =>
    have haOk := hfr.slotOk hins_wf.1
    let cond := (Frame.get c.lo c.hi sa haOk hhi &&& imm) == 0
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ haOk⟩, h_uget,
      { a with pc := if cond then tgt.toNat else a.pc + 1 },
      ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only; rw [← hfr.get hins_wf.1 haOk hhi],
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; try rfl,
      stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case jsgt8 sa tgt =>
    have haOk := hfr.slotOk hins_wf.1
    let cond := isSgt8 (Frame.get c.lo c.hi sa haOk hhi)
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ haOk⟩, h_uget,
      { a with pc := if cond then tgt.toNat else a.pc + 1 },
      ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only; rw [← hfr.get hins_wf.1 haOk hhi],
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; simp [cond, isSgt8],
      stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case jslt8 sa tgt =>
    have haOk := hfr.slotOk hins_wf.1
    let cond := isSlt8 (Frame.get c.lo c.hi sa haOk hhi)
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ haOk⟩, h_uget,
      { a with pc := if cond then tgt.toNat else a.pc + 1 },
      ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only; rw [← hfr.get hins_wf.1 haOk hhi],
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rfl,
      stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case jvgt sb si tgt =>
    have hbOk := hfr.slotOk hins_wf.1.1; have hiOk := hfr.slotOk hins_wf.1.2
    let addr := Frame.get c.lo c.hi sb hbOk hhi + Frame.get c.lo c.hi si hiOk hhi
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.1 hbOk hhi, ← hfr.get hins_wf.1.2 hiOk hhi] at hnottrap
    cases hm : AVM.memLoad a.mem 1 false addr 0xff with
    | none => rw [show AVM.memLoad a.mem 1 false (Frame.get c.lo c.hi sb hbOk hhi +
        Frame.get c.lo c.hi si hiOk hhi) 0xff = none from hm] at hnottrap; simp at hnottrap
    | some v =>
      obtain ⟨bs, hbs, hfit, hv⟩ := memLoad_bytes_spec (by decide) hmem href hm
      have hadr := addr_toUSize_toNat (by decide) hfit hmem
      have hld := ld1_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hadr.2)
      simp only [u64_ofBitVec_toBitVec] at hld
      have hv_lt : (ld1 c.mem addr.toUSize hadr.2).toNat < 256 := ld1_lt_256 ..
      have hv_eq : v = ld1 c.mem addr.toUSize hadr.2 := by
        rw [hv, ← hld, u64_and_ff_of_lt_256 hv_lt]
      have hsgt : isSgt8 v = decide (ld1 c.mem addr.toUSize hadr.2 - 1 < 0x7f) := by
        rw [hv_eq]; exact isSgt8_of_lt_256 hv_lt
      let cond : Bool := decide (ld1 c.mem addr.toUSize hadr.2 - 1 < 0x7f)
      let hs : VM.SafeStep P c :=
        ⟨hpc, hmem, hhi, by rw [h_uget]; exact ⟨hbOk, hiOk, fun _ _ _ => hadr.2⟩⟩
      refine ⟨hs, h_uget,
        { a with pc := if cond then tgt.toNat else a.pc + 1 },
        ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
        by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
           rw [← hfr.get hins_wf.1.1 hbOk hhi, ← hfr.get hins_wf.1.2 hiOk hhi, hm]
           dsimp only; rw [hsgt],
        by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; simp [cond, addr],
        stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case jvge sb si tgt =>
    have hbOk := hfr.slotOk hins_wf.1.1; have hiOk := hfr.slotOk hins_wf.1.2
    let addr := Frame.get c.lo c.hi sb hbOk hhi + Frame.get c.lo c.hi si hiOk hhi
    unfold Instr.sem AVM.dstep at hnottrap; dsimp only at hnottrap
    rw [← hfr.get hins_wf.1.1 hbOk hhi, ← hfr.get hins_wf.1.2 hiOk hhi] at hnottrap
    cases hm : AVM.memLoad a.mem 1 false addr 0xff with
    | none => rw [show AVM.memLoad a.mem 1 false (Frame.get c.lo c.hi sb hbOk hhi +
        Frame.get c.lo c.hi si hiOk hhi) 0xff = none from hm] at hnottrap; simp at hnottrap
    | some v =>
      obtain ⟨bs, hbs, hfit, hv⟩ := memLoad_bytes_spec (by decide) hmem href hm
      have hadr := addr_toUSize_toNat (by decide) hfit hmem
      have hld := ld1_of_loadBytes href hmem hbs (by simpa [u64_ofBitVec_toBitVec] using hadr.2)
      simp only [u64_ofBitVec_toBitVec] at hld
      have hv_lt : (ld1 c.mem addr.toUSize hadr.2).toNat < 256 := ld1_lt_256 ..
      have hv_eq : v = ld1 c.mem addr.toUSize hadr.2 := by
        rw [hv, ← hld, u64_and_ff_of_lt_256 hv_lt]
      let cond := isSge8 (ld1 c.mem addr.toUSize hadr.2)
      let hs : VM.SafeStep P c :=
        ⟨hpc, hmem, hhi, by rw [h_uget]; exact ⟨hbOk, hiOk, fun _ _ _ => hadr.2⟩⟩
      refine ⟨hs, h_uget,
        { a with pc := if cond then tgt.toNat else a.pc + 1 },
        ⟨if cond then tgt.toUSize else c.pc + 1, c.lo, c.hi, c.mem, c.stk, c.retCount⟩,
        by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
           rw [← hfr.get hins_wf.1.1 hbOk hhi, ← hfr.get hins_wf.1.2 hiOk hhi, hm]
           dsimp only; rw [hv_eq],
        by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only; rfl,
        stateRel_branch hwf hrel hfn hfr hle hlt hr hget rfl cond tgt hins_wf.2⟩
  case incjlt si slim tgt =>
    have hiOk := hfr.slotOk hins_wf.1.1; have hlimOk := hfr.slotOk hins_wf.1.2
    let vi := Frame.get c.lo c.hi si hiOk hhi + 1
    let p := Frame.set c.lo c.hi si vi hiOk hhi
    have hszp : p.2.size = c.hi.size := Frame.set_size ..
    have hfr' := hfr.set hins_wf.1.1 vi hiOk hhi
    have hlimOk' : Frame.SlotOk p.2 slim := fun hs => hszp ▸ hlimOk hs
    have hhi' : p.2.size < USize.size := hszp ▸ hhi
    let vlim := Frame.get p.1 p.2 slim hlimOk' hhi'
    refine ⟨⟨hpc, hmem, hhi, h_uget ▸ ⟨hiOk, hlimOk⟩⟩, h_uget,
      { a with
        pc := if vi < vlim then tgt.toNat else a.pc + 1
        frame := AVM.frameSet a.frame si vi },
      ⟨if vi < vlim then tgt.toUSize else c.pc + 1, p.1, p.2, c.mem, c.stk, c.retCount⟩,
      by rw [h_uget]; unfold Instr.sem AVM.dstep; dsimp only
         rw [← hfr.get hins_wf.1.1 hiOk hhi, ← hfr'.get hins_wf.1.2 hlimOk' hhi'],
      by rw [stepSafe_at h_uget]; unfold VM.stepSafeAux; dsimp only
         unfold Frame.withSet; dsimp only
         by_cases hs : si < 16 <;> simp [hs, p, Frame.set, Frame.withSet, vlim, vi],
      by have hrel_tmp : StateRel P
             { a with frame := AVM.frameSet a.frame si vi }
             ⟨c.pc, p.1, p.2, c.mem, c.stk, c.retCount⟩ := by
           obtain ⟨hclosed, hapc, hmem', href', har, _, hstk⟩ := hrel
           exact ⟨hclosed, hapc, hmem', href', har, ⟨fn, hfn, hfr', hle, hlt, hr⟩, hstk⟩
         simpa using stateRel_branch hwf hrel_tmp hfn hfr' hle hlt hr hget rfl
           (decide (vi < vlim)) tgt hins_wf.2⟩

/-! ## 6. Single-Step Memory Size Preservation (`VM.stepSafe_mem_size`) -/

private theorem vm_st1_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat < mem.size) :
    (st1 mem off v h).size = mem.size := Array.size_uset h

private theorem vm_st2_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 1 < mem.size) (hsz : mem.size < USize.size) :
    (st2 mem off v h hsz).size = mem.size := by
  unfold st2; dsimp only; simp only [ByteArray.uset, ByteArray.size, Array.size_uset]

private theorem vm_st4_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    (st4 mem off v h hsz).size = mem.size := by
  unfold st4; dsimp only; simp only [ByteArray.uset, ByteArray.size, Array.size_uset]

private theorem vm_st8_size (mem : ByteArray) (off : USize) (v : UInt64)
    (h : off.toNat + 7 < mem.size) (hsz : mem.size < USize.size) :
    (st8 mem off v h hsz).size = mem.size := by
  unfold st8; dsimp only; simp only [ByteArray.uset, ByteArray.size, Array.size_uset]

private theorem vm_withSet_mem_size (lo : R16) (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : Frame.SlotOk hi s) (hsz : hi.size < USize.size)
    (k : (lo' : R16) → (hi' : ByteArray) → hi'.size = hi.size → VM.StepOut) (m : ByteArray)
    (hk : ∀ lo' hi' hsz',
      match k lo' hi' hsz' with
      | VM.StepOut.done _ mem' => mem'.size = m.size
      | VM.StepOut.next s' => s'.mem.size = m.size) :
    match Frame.withSet lo hi s v h hsz k with
    | VM.StepOut.done _ mem' => mem'.size = m.size
    | VM.StepOut.next s' => s'.mem.size = m.size := by
  by_cases hs : s < 16 <;> simp [Frame.withSet, hs, hk]

private theorem vm_withSetCold_mem_size (lo : R16) (hi : ByteArray) (s : Slot) (v : UInt64)
    (h : Frame.SlotOk hi s) (hsz : hi.size < USize.size)
    (k : (lo' : R16) → (hi' : ByteArray) → hi'.size = hi.size → VM.StepOut) (m : ByteArray)
    (hk : ∀ lo' hi' hsz',
      match k lo' hi' hsz' with
      | VM.StepOut.done _ mem' => mem'.size = m.size
      | VM.StepOut.next s' => s'.mem.size = m.size) :
    match Frame.withSetCold lo hi s v h hsz k with
    | VM.StepOut.done _ mem' => mem'.size = m.size
    | VM.StepOut.next s' => s'.mem.size = m.size := by
  by_cases hs : s < 16 <;> simp [Frame.withSetCold, hs, hk]

private theorem stepCold_mem_size (P : Prog) (s : VM.State)
    (hmem : s.mem.size < USize.size) (hhi : s.hi.size < USize.size)
    (ins : Instr) (hins : VM.InstrSafe P s ins) :
    match VM.stepCold P s.pc s.lo s.hi s.mem s.stk s.retCount hmem hhi ins hins with
    | .done _ mem' => mem'.size = s.mem.size
    | .next s' => s'.mem.size = s.mem.size := by
  cases ins
  case addc | subb | umulw | smulw =>
    dsimp only [VM.stepCold]
    exact vm_withSetCold_mem_size _ _ _ _ _ _ _ s.mem fun _ _ _ =>
      vm_withSetCold_mem_size _ _ _ _ _ _ _ s.mem fun _ _ _ => rfl
  all_goals
    dsimp only [VM.stepCold] <;>
      exact vm_withSetCold_mem_size _ _ _ _ _ _ _ s.mem (fun _ _ _ => rfl)

private theorem stepSafeAux_mem_size (P : Prog) (s : VM.State)
    (hmem : s.mem.size < USize.size) (hhi : s.hi.size < USize.size)
    (ins : Instr) (hins : VM.InstrSafe P s ins) :
    match VM.stepSafeAux P s hmem hhi ins hins with
    | .done _ mem' => mem'.size = s.mem.size
    | .next s' => s'.mem.size = s.mem.size := by
  cases ins
  case ret =>
    rcases s with ⟨pc, lo, hi, mem, stk, retCount⟩
    cases stk <;> rfl
  case trap => exact False.elim hins
  case st1 => exact vm_st1_size ..
  case st2 => exact vm_st2_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case st4 => exact vm_st4_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case st8 => exact vm_st8_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  case st4x => exact vm_st4_size _ _ _ (hins.2.2.2 hhi hins.2.1 hins.2.2.1) hmem
  case st1x => exact vm_st1_size ..
  case st8d => exact vm_st8_size _ _ _ (hins.2.2 hhi hins.2.1) hmem
  all_goals
    dsimp only [VM.stepSafeAux] <;>
      first
      | exact vm_withSet_mem_size _ _ _ _ _ _ _ s.mem (fun _ _ _ => rfl)
      | exact vm_withSetCold_mem_size _ _ _ _ _ _ _ s.mem (fun _ _ _ => rfl)
      | exact stepCold_mem_size P s hmem hhi _ hins

/-- Every safe concrete VM step (`VM.stepSafe`) preserves linear memory `ByteArray.size`
(covering all hot arms, superinstructions, and `VM.stepCold`). -/
public theorem VM.stepSafe_mem_size (P : Prog) (s : VM.State) (hs : VM.SafeStep P s) :
    match VM.stepSafe P s hs with
    | .done _ mem' => mem'.size = s.mem.size
    | .next s' => s'.mem.size = s.mem.size :=
  stepSafeAux_mem_size P s hs.hmem hs.hhi (P.code.uget s.pc hs.hpc) hs.hins

end LeanQbe.T.FastInterp