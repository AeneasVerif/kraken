module

public import JasminRISCV.InstrDecl
public import Kraken.Mem

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Jasmin-lang RISC-V Execution Semantics (`memory_model.v`, `riscv.v`, `arch_sem.v`)

Faithful Lean 4 translation of jasmin-lang's memory model, RISC-V condition evaluator,
instruction/operator execution, and assembly program execution (`fetch_and_eval` / `asmsem`).
-/

@[expose] public section

namespace JasminRISCV

/-! ## Memory Model (`proofs/lang/memory_model.v`) -/

/-- Pointer operations on 32-bit pointers (`pointer_op` in `memory_model.v`). -/
def ptrAdd (p : BitVec 32) (k : Int) : BitVec 32 :=
  p + BitVec.ofInt 32 k

/-- Alignment check on 32-bit pointers (`is_align` / `is_alignE` in `memory_model.v`). -/
@[simp] def isAlign (p : BitVec 32) (sz : WSize) : Bool :=
  decide (p.toNat % sz.bytes = 0)

@[simp] def isAlignedIf (al : Aligned) (p : BitVec 32) (sz : WSize) : Bool :=
  match al with
  | .aligned => isAlign p sz
  | .unaligned => true

/-- Abstract byte-addressed memory interface (`coreMem` in `memory_model.v`, partial mode). -/
class CoreMem (M : Type) where
  get : M → BitVec 32 → Exec (BitVec 8)
  set : M → BitVec 32 → BitVec 8 → Exec M
  valid8 : M → BitVec 32 → Bool
  valid8_set : ∀ m p b m' p', set m p b = .ok m' → valid8 m' p' = valid8 m p'
  setP : ∀ m p b p' m', set m p b = .ok m' →
    get m' p' = if p == p' then .ok b else get m p'
  valid8P : ∀ m p b, (∃ m', set m p b = .ok m') ↔ valid8 m p = true
  get_valid8 : ∀ m p b, get m p = .ok b → valid8 m p = true
  get_noerrty : ∀ m p e, get m p = .error e → e ≠ .errType
  set_noerrty : ∀ m p e b, set m p b = .error e → e ≠ .errType

namespace CoreMem

def listRangeInt (n : Nat) : List Int :=
  (List.range n).map (fun k : Nat => (k : Int))

/-- Read a little-endian word from memory (`CoreMem.read` in `memory_model.v`, partial mode). -/
def read {M : Type} [CoreMem M] (m : M) (al : Aligned) (ptr : BitVec 32) (sz : WSize) :
    Exec (BitVec sz.bits) := do
  if !isAlignedIf al ptr sz then .error .errAddrInvalid
  else
    let bs ← (listRangeInt sz.bytes).mapM fun k => get m (ptrAdd ptr k)
    pure (Word.leDecode sz bs)

/-- Write a little-endian word to memory (`CoreMem.write` in `memory_model.v`, partial mode). -/
def write {M : Type} [CoreMem M] (m : M) (al : Aligned) (ptr : BitVec 32) (sz : WSize)
    (w : BitVec sz.bits) : Exec M := do
  if !isAlignedIf al ptr sz then .error .errAddrInvalid
  else
    let bytes := Word.leEncode w
    (listRangeInt sz.bytes).foldlM
      (fun acc k => set acc (ptrAdd ptr k) (bytes.getD k.toNat 0#8)) m

end CoreMem

/-! ## `Mem 32` as a Jasmin `CoreMem` -/

/-- `Mem 32` implements Jasmin's `CoreMem` interface: mapped bytes are valid (`valid8`),
reading/writing mapped bytes succeeds, and unmapped addresses fail with `errAddrInvalid`. -/
instance instCoreMemKrakenMem : CoreMem (Mem 32) where
  get m p := match m[p]? with
    | some b => .ok b.toBitVec
    | none => .error .errAddrInvalid
  set m p b := match m[p]? with
    | some _ => .ok (m.insert p (UInt8.ofBitVec b))
    | none => .error .errAddrInvalid
  valid8 m p := m[p]?.isSome
  valid8_set m p b m' p' h := by
    cases hget : m[p]? with
    | none => simp [hget] at h
    | some _ =>
      simp only [hget] at h
      have hm' : m' = m.insert p (UInt8.ofBitVec b) := (Except.ok.inj h).symm
      subst hm'
      simp only [Std.ExtHashMap.getElem?_insert]
      split
      · next heq =>
        have hpeq : p = p' := eq_of_beq heq
        subst hpeq
        simp [hget]
      · rfl
  setP m p b p' m' h := by
    cases hget : m[p]? with
    | none => simp [hget] at h
    | some _ =>
      simp only [hget] at h
      have hm' : m' = m.insert p (UInt8.ofBitVec b) := (Except.ok.inj h).symm
      subst hm'
      by_cases hpeq : p = p'
      · subst hpeq
        simp
      · simp [Std.ExtHashMap.getElem?_insert, hpeq]
  valid8P m p b := by
    constructor
    · rintro ⟨m', hm'⟩
      cases hget : m[p]? with
      | none => simp [hget] at hm'
      | some _ => simp
    · intro hv
      cases hget : m[p]? with
      | none => simp [hget] at hv
      | some _ => exact ⟨m.insert p (UInt8.ofBitVec b), by simp⟩
  get_valid8 m p b h := by
    cases hget : m[p]? with
    | none => simp [hget] at h
    | some _ => simp
  get_noerrty m p e h := by
    cases hget : m[p]? <;> simp [hget] at h
    cases h
    decide
  set_noerrty m p e b h := by
    cases hget : m[p]? <;> simp [hget] at h
    cases h
    decide

/-! ## Machine Memory & Register File (`arch_sem.v`, `riscv.v`) -/

/-- Total register map (`RegMap.map` in `arch_sem.v`). -/
abbrev RegMap := Register → BitVec 32

namespace RegMap

def set (m : RegMap) (x : Register) (v : BitVec 32) : RegMap :=
  fun z => if z == x then v else m z

@[simp] theorem get_set_same (m : RegMap) (x : Register) (v : BitVec 32) :
    (m.set x v) x = v := by
  simp [set]

@[simp] theorem get_set_ne (m : RegMap) {x y : Register} (hne : y ≠ x) (v : BitVec 32) :
    (m.set x v) y = m y := by
  simp [set, hne]

end RegMap

/-- Assembly machine data state (`asmmem` in `arch_sem.v`, empty extensions omitted). -/
structure AsmMem (M : Type) where
  asmRip : BitVec 32
  asmMem : M
  asmReg : RegMap

/-- RISC-V condition operand (`sem_cond_arg` in `riscv.v`). `none` denotes `x0 = 0`. -/
@[simp] def semCondArg (get : RegMap) : Option Register → BitVec 32
  | none => 0#32
  | some r => get r

/-- RISC-V condition kind (`sem_cond_kind` in `riscv.v`). -/
@[simp] def semCondKind (ck : ConditionKind) (x y : BitVec 32) : Bool :=
  match ck with
  | .eq => x == y
  | .ne => x != y
  | .lt sg => Word.wlt sg x y
  | .ge sg => Word.wle sg y x

/-- Evaluate a RISC-V branch condition (`riscv_eval_cond` in `riscv.v`). -/
@[simp] def riscvEvalCond (get : RegMap) (c : Condt) : Exec Bool :=
  .ok (semCondKind c.condKind (semCondArg get c.condFst) (semCondArg get c.condSnd))

/-! ## Operand Evaluation & Instruction Execution (`arch_sem.v`) -/

def wordOfScale (n : Nat) : BitVec 32 :=
  Word.wrepr uptr ((2 : Int) ^ n)

def decodeRegAddr {M : Type} (s : AsmMem M) (a : RegAddress) : BitVec 32 :=
  let disp := a.disp
  let base := match a.base with | some r => s.asmReg r | none => 0#32
  let scale := wordOfScale a.scale
  let offset := match a.offset with | some r => s.asmReg r | none => 0#32
  disp + base + scale * offset

def decodeAddr {M : Type} (s : AsmMem M) : Address → BitVec 32
  | .reg ra => decodeRegAddr s ra
  | .rip ofs => s.asmRip + ofs

def lo16 (p : BitVec 32) : BitVec 32 :=
  Word.zeroExtend uptr (Word.zeroExtend .u16 p)

def hi16 (p : BitVec 32) : BitVec 32 :=
  lo16 (Word.wshr p 16)

def ripImm (k : RipImmKind) (p : BitVec 32) : BitVec 32 :=
  match k with
  | .ripLo16 => lo16 p
  | .ripHi16 => hi16 p

def evalAsmArg {M : Type} [CoreMem M] (k : AddrKind) (s : AsmMem M) (a : AsmArg) (ty : LType) :
    Exec Value :=
  match a with
  | .condt c => do
    let b ← riscvEvalCond s.asmReg c
    pure (.vbool b)
  | .imm _ w =>
    match ty with
    | .lword sz => pure (.vword sz (Word.signExtend sz w))
    | _ => .error .errType
  | .immRip rk ofs =>
    match ty with
    | .lword sz => pure (.vword sz (Word.zeroExtend sz (ripImm rk (s.asmRip + ofs))))
    | _ => .error .errType
  | .reg r => pure (.vword riscvRegSize (s.asmReg r))
  | .addr addr =>
    let eff := decodeAddr s addr
    match ty with
    | .lword sz =>
      match k with
      | .akCompute => pure (.vword sz (Word.zeroExtend sz eff))
      | .akMem al => do
        let w ← CoreMem.read s.asmMem al eff sz
        pure (.vword sz w)
    | _ => .error .errType

def evalArgInV {M : Type} [CoreMem M] (s : AsmMem M) (args : List AsmArg) (ad : ArgDesc)
    (ty : LType) : Exec Value :=
  match ad with
  | .adImplicit (.reg r) => pure (.vword riscvRegSize (s.asmReg r))
  | .adExplicit k i or_ =>
    match args[i]? with
    | none => .error .errType
    | some a =>
      if !checkOreg or_ a then .error .errType
      else evalAsmArg k s a ty

def evalArgsIn {M : Type} [CoreMem M] (s : AsmMem M) (args : List AsmArg)
    (ain : List ArgDesc) (tin : List LType) : Exec (List Value) :=
  if ain.length != tin.length then .error .errType
  else (ain.zip tin).mapM fun (ad, ty) => evalArgInV s args ad ty

def evalInstrOp {M : Type} [CoreMem M] (idesc : InstrDesc) (args : List AsmArg) (s : AsmMem M) :
    Exec (List Value) := do
  if !idesc.idValid then .error .errType
  else if !checkIArgsKinds idesc.idArgsKinds args then .error .errType
  else
    let vs ← evalArgsIn s args idesc.idIn idesc.idTin
    idesc.idSemi vs

def maskWord (f : MsbFlag) (sz : WSize) (old : BitVec 32) : BitVec 32 :=
  let mask := match f with
    | .msbMerge => Word.wshl (BitVec.allOnes 32) (sz.bits : Int)
    | .msbClear => 0#32
  old &&& mask

def wordExtend (f : MsbFlag) (sz : WSize) (old : BitVec 32) (new : BitVec sz.bits) : BitVec 32 :=
  maskWord f sz old ^^^ Word.zeroExtend riscvRegSize new

@[simp] theorem maskWord_u32 (f : MsbFlag) (old : BitVec 32) :
    maskWord f .u32 old = 0#32 := by
  cases f <;> simp [maskWord, Word.wshl]

@[simp] theorem wordExtend_u32 (f : MsbFlag) (old new : BitVec 32) :
    wordExtend f .u32 old new = new := by
  simp [wordExtend, maskWord_u32, Word.zeroExtend]

def memWriteMem {M : Type} [CoreMem M] (al : Aligned) (l : BitVec 32) (sz : WSize)
    (w : BitVec sz.bits) (s : AsmMem M) : Exec (AsmMem M) := do
  let m ← CoreMem.write s.asmMem al l sz w
  pure { s with asmMem := m }

def memWriteReg {M : Type} (f : MsbFlag) (r : Register) (sz : WSize) (w : BitVec sz.bits)
    (s : AsmMem M) : AsmMem M :=
  { s with asmReg := s.asmReg.set r (wordExtend f sz (s.asmReg r) w) }

def memWriteWord {M : Type} [CoreMem M] (f : MsbFlag) (s : AsmMem M) (args : List AsmArg)
    (ad : ArgDesc) (sz : WSize) (w : BitVec sz.bits) : Exec (AsmMem M) :=
  match ad with
  | .adImplicit (.reg r) => pure (memWriteReg f r sz w s)
  | .adExplicit k i or_ =>
    match args[i]? with
    | none => .error .errType
    | some a =>
      if !checkOreg or_ a then .error .errType
      else match a with
        | .reg r => pure (memWriteReg f r sz w s)
        | .addr addr =>
          match k with
          | .akMem al => memWriteMem al (decodeAddr s addr) sz w s
          | .akCompute => .error .errType
        | _ => .error .errType

def memWriteVal {M : Type} [CoreMem M] (f : MsbFlag) (args : List AsmArg) (ad : ArgDesc)
    (ty : LType) (v : Value) (s : AsmMem M) : Exec (AsmMem M) :=
  match ty with
  | .lword sz => do
    let w ← toWord sz v
    memWriteWord f s args ad sz w
  | .lbool => .error .errType

def memWriteVals {M : Type} [CoreMem M] (f : MsbFlag) (s : AsmMem M) (args : List AsmArg)
    (outs : List ArgDesc) (tout : List LType) (vs : List Value) : Exec (AsmMem M) :=
  if outs.length != tout.length || tout.length != vs.length then .error .errType
  else ((outs.zip tout).zip vs).foldlM (fun acc ((ad, ty), v) => memWriteVal f args ad ty v acc) s

def execInstrOp {M : Type} [CoreMem M] (idesc : InstrDesc) (args : List AsmArg) (s : AsmMem M) :
    Exec (AsmMem M) := do
  let vs ← evalInstrOp idesc args s
  memWriteVals idesc.idMsbFlag s args idesc.idOut idesc.idTout vs

def evalOp {M : Type} [CoreMem M] (core : Riscv32Core) (o : RiscvOp) (args : List AsmArg)
    (s : AsmMem M) : Exec (AsmMem M) :=
  execInstrOp (riscvInstrDesc core o) args s

/-! ## Extra Operations (`riscv_extra.v`) -/

/-- `assemble_extra` for `SWAP` and `Oriscv_add_large_imm` (`riscv_extra.v`), at the assembly
register/immediate level. -/
def assembleExtraSwap (x y z w : Register) : List (RiscvOp × List AsmArg) :=
  [ (.XOR, [.reg x, .reg z, .reg w]),
    (.XOR, [.reg y, .reg x, .reg w]),
    (.XOR, [.reg x, .reg x, .reg y]) ]

def assembleExtraAddLargeImm (x y : Register) (imm : BitVec 32) :
    List (RiscvOp × List AsmArg) :=
  let i := imm.toInt
  if i == 0 then
    if x == y then [] else [(.MV, [.reg x, .reg y])]
  else if decide (-2048 ≤ i ∧ i < 2048) then
    [(.ADDI, [.reg x, .reg y, .imm .u32 imm])]
  else
    [(.LI, [.reg x, .imm .u32 imm]), (.ADD, [.reg x, .reg y, .reg x])]

/-! ## Program-Level Assembly Semantics (`label.v`, `arch_sem.v`) -/

abbrev FunName := String
abbrev Label := String
abbrev RemoteLabel := FunName × Label

inductive LabelKind
  | internalLabel
  | externalLabel
  deriving DecidableEq, Repr, Inhabited

/-- Abstract encoding/decoding of remote labels (`label_layout` in `label.v`). -/
class LabelLayout where
  encodeLabel : List RemoteLabel → RemoteLabel → Option (BitVec 32)
  decodeLabel : List RemoteLabel → BitVec 32 → Option RemoteLabel
  decode_encode_label : ∀ dom lbl,
    (dom.length : Int) ≤ (2 : Int) ^ 32 →
    lbl ∈ dom →
    (encodeLabel dom lbl).bind (decodeLabel dom) = some lbl

/-- Abstract syscall oracle (`asm_syscall_sem` in `arch_sem.v`). -/
class AsmSyscallSem (M : Type) where
  evalSyscall : String → AsmMem M → Exec (AsmMem M)

/-- Assembly instructions (`asm_i_r` in `arch_decl.v`). -/
inductive AsmIR
  | align
  | label (k : LabelKind) (lbl : Label)
  | storeLabel (dst : Register) (lbl : Label)
  | jmp (lbl : RemoteLabel)
  | jmpi (d : AsmArg)
  | jcc (lbl : Label) (ct : Condt)
  | jal (d : Register) (lbl : RemoteLabel)
  | call (lbl : RemoteLabel)
  | poppc
  | asmOp (op : RiscvOp) (args : List AsmArg)
  | sysCall (name : String)
  | declassifyVal
  | declassifyMem
  deriving Repr

abbrev AsmCode := List AsmIR

structure AsmFundef where
  body : AsmCode
  isExport : Bool := false
  deriving Repr

structure AsmProg where
  funcs : List (FunName × AsmFundef)
  deriving Repr

structure AsmState (M : Type) where
  asmM  : AsmMem M
  asmF  : FunName
  asmC  : AsmCode
  asmIp : Nat

def AsmState.writeIp {M : Type} (ip : Nat) (s : AsmState M) : AsmState M :=
  { s with asmIp := ip }

def AsmState.updateNext {M : Type} (m : AsmMem M) (s : AsmState M) : AsmState M :=
  { s with asmM := m, asmIp := s.asmIp + 1 }

def findLabel (lbl : Label) (c : AsmCode) : Exec Nat :=
  match c.findIdx? (fun i => match i with | .label _ lbl' => lbl == lbl' | _ => false) with
  | some idx => .ok idx
  | none => .error .errType

def getFundef (funcs : List (FunName × AsmFundef)) (fn : FunName) : Option AsmFundef :=
  (funcs.find? (fun p => p.1 == fn)).map Prod.snd

def externalLabelsInCode (body : AsmCode) : List Label :=
  body.filterMap fun
    | .label .externalLabel lbl => some lbl
    | _ => none

def labelsInProg (p : AsmProg) : List RemoteLabel :=
  p.funcs.flatMap fun (fn, fd) => (externalLabelsInCode fd.body).map (fn, ·)

def returnAddressFrom {M : Type} [LabelLayout] (p : AsmProg) (s : AsmState M) :
    Option (BitVec 32) :=
  match s.asmC[s.asmIp + 1]? with
  | some (.label .externalLabel lbl) => LabelLayout.encodeLabel (labelsInProg p) (s.asmF, lbl)
  | _ => none

def evalJMP {M : Type} (p : AsmProg) (dst : RemoteLabel) (s : AsmState M) : Exec (AsmState M) :=
  let (fn, lbl) := dst
  match getFundef p.funcs fn with
  | some fd => do
    let ip ← findLabel lbl fd.body
    pure { asmM := s.asmM, asmF := fn, asmC := fd.body, asmIp := ip + 1 }
  | none => .error .errType

def evalJcc {M : Type} (lbl : Label) (ct : Condt) (s : AsmState M) : Exec (AsmState M) := do
  let b ← riscvEvalCond s.asmM.asmReg ct
  if b then
    let ip ← findLabel lbl s.asmC
    pure (s.writeIp (ip + 1))
  else
    pure (s.writeIp (s.asmIp + 1))

def evalPOP {M : Type} [CoreMem M] (s : AsmState M) : Exec (AsmState M × BitVec 32) := do
  let sp := s.asmM.asmReg .SP
  let v ← CoreMem.read s.asmM.asmMem .aligned sp .u32
  let m := memWriteReg .msbClear .SP .u32 (sp + Word.wrepr uptr 4) s.asmM
  pure (s.updateNext m, v)

def evalPUSH {M : Type} [CoreMem M] (w : BitVec 32) (s : AsmState M) : Exec (AsmState M) := do
  let sp := s.asmM.asmReg .SP
  let m ← memWriteMem .aligned (sp - Word.wrepr uptr 4) .u32 w s.asmM
  let m := memWriteReg .msbClear .SP .u32 (sp - Word.wrepr uptr 4) m
  pure (s.updateNext m)

/-- Note: On RISC-V, `veneer_regs = []` (`arch_decl.v`), so `veneer_kill` is identity. -/
def evalInstr {M : Type} [CoreMem M] [LabelLayout] [AsmSyscallSem M] (core : Riscv32Core)
    (p : AsmProg) (i : AsmIR) (s : AsmState M) : Exec (AsmState M) :=
  match i with
  | .align | .label _ _ => .ok (s.writeIp (s.asmIp + 1))
  | .storeLabel dst lbl =>
    match LabelLayout.encodeLabel (labelsInProg p) (s.asmF, lbl) with
    | some ptr =>
      let m := memWriteReg .msbMerge dst .u32 ptr s.asmM
      .ok (s.updateNext m)
    | none => .error .errType
  | .jmp lbl => evalJMP p lbl s
  | .jmpi d => do
    let v ← evalAsmArg (.akMem .aligned) s.asmM d (.lword uptr)
    let ptr ← toWord uptr v
    match LabelLayout.decodeLabel (labelsInProg p) ptr with
    | some lbl => evalJMP p lbl s
    | none => .error .errType
  | .jcc lbl ct => evalJcc lbl ct s
  | .jal d lbl =>
    match returnAddressFrom p s with
    | some ra =>
      let s' := s.updateNext (memWriteReg .msbClear d .u32 ra s.asmM)
      evalJMP p lbl s'
    | none => .error .errType
  | .call lbl =>
    match returnAddressFrom p s with
    | some ra => do
      let s' ← evalPUSH ra s
      evalJMP p lbl s'
    | none => .error .errType
  | .poppc => do
    let (s', dst) ← evalPOP s
    match LabelLayout.decodeLabel (labelsInProg p) dst with
    | some lbl => evalJMP p lbl s'
    | none => .error .errType
  | .asmOp o args => do
    let m ← evalOp core o args s.asmM
    .ok (s.updateNext m)
  | .sysCall o => do
    let m ← AsmSyscallSem.evalSyscall o s.asmM
    .ok (s.updateNext m)
  | .declassifyVal | .declassifyMem =>
    .ok (s.updateNext s.asmM)

def fetchAndEval {M : Type} [CoreMem M] [LabelLayout] [AsmSyscallSem M] (core : Riscv32Core)
    (p : AsmProg) (s : AsmState M) : Exec (AsmState M) :=
  match s.asmC[s.asmIp]? with
  | some i => evalInstr core p i s
  | none => .error .errType

/-- Single loop step (`asmsem_body` in `arch_sem.v`). -/
def asmsemBody {M : Type} [CoreMem M] [LabelLayout] [AsmSyscallSem M] (core : Riscv32Core)
    (p : AsmProg) (endpc : FunName × Nat) (s : AsmState M) :
    Exec (Sum (AsmState M) (AsmState M)) :=
  if endpc == (s.asmF, s.asmIp) then .ok (.inr s)
  else do
    let s0 ← fetchAndEval core p s
    .ok (.inl s0)

/-- Bounded execution (`asmsem_body_n` in `arch_sem.v`). -/
def asmsemN {M : Type} [CoreMem M] [LabelLayout] [AsmSyscallSem M] (core : Riscv32Core)
    (p : AsmProg) (endpc : FunName × Nat) :
    Nat → AsmState M → Exec (Sum (AsmState M) (AsmState M))
  | 0, s => asmsemBody core p endpc s
  | n + 1, s => do
    match ← asmsemBody core p endpc s with
    | .inl s' => asmsemN core p endpc n s'
    | .inr s' => .ok (.inr s')

end JasminRISCV
