module

public import KrakenSDM.Proofs.Witness
public import KrakenSDM.Coverage
public import KrakenSDM.Scope
public import Kraken.X64.PrintATT

open Kraken.X64

/-!
# Differential testing: Kraken against the generated model of Intel's spec

Runs the same instruction from the same state through Kraken's `Instr.interp` and through the
spec form that decodes its encoding, and compares the results.

Both sides are nondeterministic (`Kraken.Effects.undefined`, `UNSPECIFIED`). Each side runs twice, with
every unspecified value all zeros and then all ones; a state component is *determined* on a side
when both runs agree. Soundness (Kraken's claims hold of every spec behaviour) requires:

- if the spec faults, Kraken does not complete normally;
- every component Kraken determines, the spec determines, to the same value.

A component the spec determines and Kraken does not, or a fault on Kraken's side only, is a loss
of precision: a failure of completeness (`CompleteFor`). It is an error unless the instruction is
listed in `imprecise` (see `RATCHET.md`); a listed instruction that shows no imprecision in a run
is reported, so that stale entries are noticed. Two oracles can miss an unspecified value that happens to agree under both; this is
a test, not a proof.

Spec runs check bitvector widths (see `Isa.checked`); run with `LEAN_ABORT_ON_PANIC=1`.
-/

@[expose] public section

namespace KrakenSDM.Diff

open KrakenSDM.Spec

instance : Inhabited Reg64 := ⟨.rax⟩
instance : Inhabited RegMm := ⟨.mm0⟩
instance : Inhabited Width := ⟨.W64⟩
instance : Inhabited CondCode := ⟨.o⟩

abbrev R := StateM StdGen

def rnd (n : Nat) : R Nat := modifyGet fun g => randNat g 0 (n - 1)
def pickR {α} [Inhabited α] (xs : Array α) : R α := do return xs[← rnd xs.size]!

/-- A 64-bit value, biased towards edge cases. -/
def rnd64 : R (BitVec 64) := do
  match ← rnd 8 with
  | 0 => return 0
  | 1 => return BitVec.allOnes 64
  | 2 => return BitVec.ofNat 64 (← rnd 256)
  | 3 => return BitVec.ofNat 64 (2 ^ (← rnd 64))
  | 4 => return -(BitVec.ofNat 64 (2 ^ (← rnd 64)))
  | _ => return BitVec.ofNat 64 ((← rnd (2 ^ 32)) * 2 ^ 32 + (← rnd (2 ^ 32)))

def rndBool : R Bool := return (← rnd 2) == 1

/-! ## States -/

/-- Data memory: `memSize` bytes at `memBase`, canonical and below 2^47 (so in user space in every paging mode). -/
def memBase : BitVec 64 := 0x100000
def memSize : Nat := 256
def codeBase : BitVec 64 := 0x400000

def regsOf (f : Reg64 → BitVec 64) : Reg64s :=
  Reg64.all.foldl (fun s r => s.set64 r (f r)) {}

def zmmsOf (f : RegMm → BitVec 512) : RegZmms :=
  RegMm.all.foldl (fun s r => s.set512 r (f r)) {}

def rndState : R MachineData := do
  let mut g : Array (BitVec 64) := #[]
  for _ in [0:16] do g := g.push (← rnd64)
  let mut z : Array (BitVec 512) := #[]
  for _ in [0:32] do z := z.push ((← rnd64) ++ (← rnd64) ++ (← rnd64) ++ (← rnd64) ++
                                   (← rnd64) ++ (← rnd64) ++ (← rnd64) ++ (← rnd64))
  let mut m : Mem 64 := ∅
  for i in [0:memSize] do m := m.insert (memBase + BitVec.ofNat 64 i) (UInt8.ofNat (← rnd 256))
  return { regs := regsOf (fun r => g[r.num]!), zmms := zmmsOf (fun r => z[r.num]!),
           status := ⟨← rndBool, ← rndBool, ← rndBool, ← rndBool, ← rndBool, ← rndBool⟩,
           df := ← rndBool, dmem := m }

/-- The spec state the test starts from: the `witness` of `Proofs/Witness.lean`, which is proved to
satisfy the hypotheses of the soundness and completeness theorems (`witness_ok`). -/
def specState (s : MachineData) (pc : BitVec 64) (code : List UInt8) : St :=
  witness ⟨s, Int64.ofBitVec pc⟩ code

/-! ## Running both sides -/

inductive Result
  | ok (comps : List (String × String))
  | fault (why : String)
  /-- The spec model itself failed: a translator or environment problem, or something out of scope. -/
  | specFail (why : String)
  deriving Inhabited

def hex {n} (v : BitVec n) : String := s!"0x{String.ofList (Nat.toDigits 16 v.toNat)}"

def memComps (m : Mem 64) : List (String × String) :=
  (List.range memSize).map fun i =>
    (s!"mem[{i}]", toString ((m.get? (memBase + BitVec.ofNat 64 i)).map (·.toNat)))

def regNames : Array String :=
  #["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]

def comps (g : Nat → BitVec 64) (z : Nat → BitVec 512) (f : StatusFlags) (df : Bool)
    (pc : BitVec 64) (m : Mem 64) : List (String × String) :=
  (List.range 16).map (fun i => (regNames[i]!, hex (g i))) ++
  (List.range 32).map (fun i => (s!"zmm{i}", hex (z i))) ++
  [("cf", toString f.cf), ("pf", toString f.pf), ("af", toString f.af), ("zf", toString f.zf),
   ("sf", toString f.sf), ("of", toString f.of), ("df", toString df), ("pc", hex pc)] ++
  memComps m

/-- Label addresses for one test. Each label gets its own, so a constant that names the wrong
label gets the wrong value. -/
abbrev LabelMap := List (Label × Int64)

@[instance_reducible] def labelsOf (m : LabelMap) : Labels := ⟨fun l => m.lookup l⟩

partial def runEffects (h : UInt64) : Effects → Except String MachineState
  | .done st => .ok st
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    runEffects h (ok ())
  | @Kraken.Effects.undefined _ _ t cont => runEffects h (cont (t.from_hash h))
  | .unimplemented msg => .error s!"unimplemented: {msg}"
  | .gp_unaligned a _ => .error s!"#GP unaligned {hex a}"
  | .nonmem_load _ a _ _ => .error s!"load outside memory {hex a}"
  | .nonmem_store _ a _ _ => .error s!"store outside memory {hex a}"
  | .nonmem_rmw _ a _ _ _ => .error s!"read-modify-write outside memory {hex a}"
  | .divide_error => .error "#DE"
  | .unaligned_sp sp => .error s!"unaligned sp {hex sp}"

/-- The instruction's span, at `pc` with `len` bytes. -/
def span (pc : BitVec 64) (len : Nat) : Std.Rco Int64 :=
  ⟨Int64.ofBitVec pc, Int64.ofBitVec (pc + BitVec.ofNat 64 len)⟩

def runKraken (i : Instr) (s : MachineData) (pc : BitVec 64) (len : Nat) (labels : LabelMap)
    (h : UInt64) : Result :=
  match runEffects h (@Kraken.run (labelsOf labels) i s (span pc len)) with
  | .error e => .fault e
  | .ok st =>
    .ok (comps (fun j => st.data.regs.get64 Reg64.all[j]!) (fun j => st.data.zmms.get512 RegMm.all[j]!)
      st.data.status st.data.df st.pc.toBitVec st.data.dmem)

def runOutcome {α} (pick : (w : Nat) → BitVec w) : Outcome α → Except (Bool × String) α
  | .ok a => .ok a
  | .exc v => .error (true, s!"exception {v}")
  | .fail m => .error (false, m)
  | .choose w k => runOutcome pick (k (pick w))

def statusOf (r : BitVec 64) : StatusFlags :=
  ⟨r.getLsbD 0, r.getLsbD 2, r.getLsbD 4, r.getLsbD 6, r.getLsbD 7, r.getLsbD 11⟩

def runSpec (e : Enc) (s : MachineData) (pc : BitVec 64) (ones : Bool) : Result :=
  let pick : (w : Nat) → BitVec w := fun w => if ones then BitVec.allOnes w else 0
  match runOutcome pick (Sdm.run e (specState s pc e.bytes)) with
  | .error (true, m) => .fault m
  | .error (false, m) => .specFail m
  | .ok ((), σ) =>
    if (List.range 16).any (fun j => σ.gpr ⟨(16 + j) % 32, Nat.mod_lt _ (by decide)⟩ != 0) then
      .specFail "wrote R16-R31"
    else .ok (comps (fun j => σ.gpr ⟨j % 32, Nat.mod_lt _ (by decide)⟩)
      (fun j => σ.zmm ⟨j % 32, Nat.mod_lt _ (by decide)⟩) (statusOf σ.rflags) (σ.rflags.getLsbD 10)
      σ.rip σ.mem)

/-! ## Comparison -/

inductive Verdict
  | agree
  | bothFault
  /-- Kraken faults or is unimplemented where the spec completes: Kraken is weaker, not unsound. -/
  | krakenOnlyFault (why : String)
  /-- Kraken leaves undetermined what the spec determines. -/
  | imprecise (names : List String)
  /-- A soundness violation: the spec faults and Kraken completes, or Kraken determines a
  component the spec does not determine to the same value. -/
  | unsound (why : String)
  | specFail (why : String)

/-- Compare components across the four runs. -/
def compareComps (k0 k1 s0 s1 : List (String × String)) : Verdict := Id.run do
  let mut bad : List String := []
  let mut loose : List String := []
  for ((n, a), (_, b), (_, c), (_, d)) in k0.zip (k1.zip (s0.zip s1)) do
    let kDet := a == b
    let sDet := c == d
    if kDet && !sDet then bad := s!"{n}: Kraken {a}, spec unspecified ({c} / {d})" :: bad
    else if kDet && sDet && a != c then bad := s!"{n}: Kraken {a}, spec {c}" :: bad
    else if !kDet && sDet then loose := n :: loose
  if !bad.isEmpty then return .unsound ("; ".intercalate bad.reverse)
  if !loose.isEmpty then return .imprecise loose.reverse
  return .agree

def compare (k0 k1 s0 s1 : Result) : Verdict :=
  match s0, s1 with
  | .specFail m, _ | _, .specFail m => .specFail m
  | .fault m, _ | _, .fault m =>
    match k0, k1 with
    | .fault _, .fault _ => .bothFault
    | _, _ => .unsound s!"spec: {m}; Kraken completes"
  | .ok c0, .ok c1 =>
    match k0, k1 with
    | .ok d0, .ok d1 => compareComps d0 d1 c0 c1
    | .fault m, _ | _, .fault m => .krakenOnlyFault m
    | _, _ => .specFail "impossible"

/-! ## Instructions -/

def rndWidth : R Width := pickR #[.W8, .W16, .W32, .W64]

def rndReg : (w : Width) → R (Reg w)
  | .W8 => do
    if (← rnd 5) == 0 then return (#[Reg.ah, .bh, .ch, .dh]).getD (← rnd 4) .ah
    else return .low (← pickR Reg64.all) .W8
  | w => do return .low (← pickR Reg64.all) w

def rndDisp : R Int64 := do
  match ← rnd 6 with
  | 0 | 1 => return 0
  | 2 => return Int64.ofInt ((← rnd 256 : Nat) - 128)
  | 3 => return Int64.ofInt ((← rnd 65536 : Nat) - 32768)
  | 4 => return pickR' [127, -128, 128, -129]
  | _ => return Int64.ofInt ((← rnd (2 ^ 32) : Nat) - 2 ^ 31)
where pickR' (xs : List Int) : Int64 := Int64.ofInt xs.head!

/-- Where a constant sits: anywhere but the two places below; a `rip`-relative displacement; a
branch target. -/
inductive Pos | plain | rip | branch
  deriving BEq

/-- A constant in one of an instruction's slots, and the value it is to have. Values are chosen
first, and labels placed afterwards to give them (`Slots.labels`), because a relative constant's
value depends on where the instruction ends, and the length depends on the values. The bare
`after_current_instruction` takes the value placement gives it (`Slot.valueAt`). -/
structure Slot where
  expr : ConstExpr
  value : Int64
  pos : Pos := .plain
  /-- The address of the second label, in a constant with two. -/
  aux : Int64 := 0

abbrev Slots := Array Slot

/-- A constant with value `v`. Labels are named after their slot, so they are distinct. A branch
target is a label minus the end of the instruction (`relTo`), as Kraken's parser produces; so is a
`rip`-relative displacement, most of the time, or a label plus a literal minus the end (the parser's
`L+k(%rip)`). Elsewhere it is any of the shapes `ConstExpr` allows: a literal; a label, alone, plus
or minus a literal; a difference of labels, alone or nested; a label minus the end of the
instruction, or the end minus a label; or the end alone (Kraken has no constant for the start of
the instruction since kraken#388). -/
def rndConst (v : Int64) (pos : Pos := .plain) : StateT Slots R ConstExpr := do
  let n := (← get).size
  let (l, m) := (s!"L{n}", s!"M{n}")
  let k : Int64 := Int64.ofInt ((← (rnd 256 : R Nat)) - 128)
  let j : Int64 := Int64.ofInt ((← (rnd 256 : R Nat)) - 128)
  let aux : Int64 ← if (← (rnd 4 : R Nat)) == 0 then pure (Int64.ofBitVec (← rnd64))
    else pure (Int64.ofBitVec codeBase + Int64.ofNat (← rnd 65536) - 32768)
  let shape : Nat ← match pos with
    | .branch => pure 0
    | .rip => pure (#[0, 0, 0, 1, 4, 5, 11, 11].getD (← rnd 8) 0)
    | .plain => pure (#[1, 1, 1, 1, 2, 3, 4, 5, 7, 9, 10].getD (← rnd 11) 1)
  let e : ConstExpr := match shape with
    | 0 => relTo l
    | 1 => .int64 v
    | 2 => .label l
    | 3 => .add (.label l) (.int64 k)
    | 4 => .sub (.label l) (.label m)
    | 5 => .sub (.add (.label l) (.int64 k)) (.sub (.label m) (.int64 j))
    | 7 => .sub .after_current_instruction (.label l)
    | 9 => .after_current_instruction
    | 10 => .sub (.label l) (.int64 k)
    | _ => .sub (.add (.label l) (.int64 k)) .after_current_instruction
  modify (·.push { expr := e, value := v, pos, aux })
  return e

/-- The value a slot has in an instruction at `p`. -/
def Slot.valueAt (s : Slot) (p : Std.Rco Int64) : Int64 :=
  match s.expr with
  | .after_current_instruction => p.upper
  | _ => s.value

/-- The evaluator the slots describe, for an instruction at `p`. A literal with no slot (from a
generator that records none, `Source`) has its own value, as it does in a slot. Any other constant
without a slot gets 0; the callers skip an instruction whose labels the slots do not all resolve
(`Slots.resolves`), since Kraken's own evaluation would reach `unresolvedLabel` there. -/
def Slots.val (sl : Slots) (p : Std.Rco Int64) : Val := fun c =>
  match (sl.find? (·.expr == c)).map (·.valueAt p), c with
  | some v, _ => v
  | none, .int64 v => v
  | none, _ => 0

/-- Label addresses giving each slot its value, for an instruction at `p`. -/
def Slots.labels (sl : Slots) (p : Std.Rco Int64) : LabelMap :=
  sl.toList.flatMap fun s => match s.expr with
    | .label l => [(l, s.value)]
    | .add (.label l) (.int64 k) => [(l, s.value - k)]
    | .sub (.label l) (.int64 k) => [(l, s.value + k)]
    | .sub (.add (.label l) (.int64 k)) .after_current_instruction => [(l, p.upper + s.value - k)]
    | .sub (.label l) .after_current_instruction => [(l, p.upper + s.value)]
    | .sub .after_current_instruction (.label l) => [(l, p.upper - s.value)]
    | .sub (.label l) (.label m) => [(m, s.aux), (l, s.aux + s.value)]
    | .sub (.add (.label l) (.int64 k)) (.sub (.label m) (.int64 j)) =>
      [(m, s.aux), (l, s.value + (s.aux - j) - k)]
    | _ => []

/-- Whether the labels the slots define at `p` resolve every label `i` uses. -/
def Slots.resolves (sl : Slots) (i : Instr) (p : Std.Rco Int64) : Bool :=
  let labels := sl.labels p
  i.usedLabels.all fun l => (labels.lookup l).isSome

/-- A slot whose value Kraken's own evaluation under `labels` does not give, if any: a check on
`Slots.labels`, so that the test exercises the values it means to. -/
def Slots.check (sl : Slots) (labels : LabelMap) (p : Std.Rco Int64) : Option String :=
  sl.toList.findSome? fun s =>
    let got := if s.expr.usedLabels.all fun l => (labels.lookup l).isSome then
      some (@ConstExpr.interp! (labelsOf labels) s.expr p) else none
    if got == some (s.valueAt p) then none
    else some s!"{repr s.expr} is {repr got} under the labels, not {s.valueAt p}"

/-- Point `rip`-relative displacements into the data memory, most of the time. A literal one is
fixed by the instruction, and stays where it points. -/
def Slots.aim (sl : Slots) (upper : BitVec 64) : R Slots := sl.mapM fun s => do
  if s.pos != .rip || s.expr matches .int64 _ || (← rnd 8) == 0 then return s
  let off ← if (← rndBool) then pure (16 * (← rnd (memSize / 16 - 1))) else rnd (memSize - 16)
  return { s with value := Int64.ofBitVec (memBase + BitVec.ofNat 64 off - upper) }

/-- The value of an absolute address (no base, no index): in the data memory most of the time,
aligned to 16 half of the time; otherwise any displacement, which mostly faults, or a value beyond
32 bits, which only `mov` with the accumulator encodes (`moffs`, `A0`-`A3`). -/
def rndAbs : R Int64 := do
  let k ← rnd 16
  if k == 0 then return Int64.ofBitVec ((← rnd64) ||| (1 <<< 40 : BitVec 64))
  else if k == 1 then rndDisp
  else
    let off ← if (← rndBool) then pure (16 * (← rnd (memSize / 16 - 1))) else rnd (memSize - 16)
    return Int64.ofBitVec (memBase + BitVec.ofNat 64 off)

/-- The address of a `moffs` operand (`mov` between the accumulator and an absolute address): in
the data memory as `rndAbs` draws it, or a value that fits a sign-extended 32-bit displacement
only unsigned (`0x80000000`..`0xFFFFFFFF`), below `-2^31`, or beyond 32 bits, which only the
`moffs` encoding reaches (and which fault, the data memory being low). -/
def rndMoffs : R Int64 := do
  match ← rnd 4 with
  | 0 => rndAbs
  | 1 => return Int64.ofNat (2 ^ 31 + (← rnd (2 ^ 31)))
  | 2 => return Int64.ofInt (-(2 ^ 31) - 1 - (← rnd (2 ^ 20)))
  | _ => return Int64.ofBitVec ((← rnd64) ||| (1 <<< 40 : BitVec 64))

/-- A memory operand: `rip`-relative, without a base (an absolute address, or an index alone, which
`placeMemory` aims), or with a base register and maybe an index. -/
def rndAddr : StateT Slots R AddrExpr := do
  let k : Nat ← (rnd 6 : R Nat)
  if k == 0 then
    return { base := some .rip, idx := none, disp := ← rndConst (← rndDisp) .rip }
  if k == 1 then
    if (← (rndBool : R Bool)) then return { base := none, idx := none, disp := ← rndConst (← rndAbs) }
    let idx : AddrIndex := ⟨← pickR Reg64.all, ← pickR #[.W8, .W16, .W32, .W64]⟩
    return { base := none, idx := some idx, disp := ← rndConst (← rndDisp) }
  let base ← pickR Reg64.all
  let idx ← if (← (rnd 3 : R Nat)) == 0 then pure none
    else pure (some ⟨← pickR Reg64.all, ← pickR #[.W8, .W16, .W32, .W64]⟩)
  return { base := some (.reg base), idx, disp := ← rndConst (← rndDisp) }

/-- The address size for an instruction with memory operand `m` (`none` if it has none): 32 bits
(`67`) a third of the time when `m` is in scope there (`memInScope32`), else 64. -/
def rndAwOf (m : Option AddrExpr) : R Width := do
  if memInScope32 m && (← rnd 3) == 0 then return .W32 else return .W64

/-- `rndAwOf` for an instruction with operand `o`. -/
def rndAw {w : Width} (o : RegOrMem w) : R Width := rndAwOf o.mem?

/-- The address size for the vector operation `op` (`rndAw`): 32 bits (`67`) a third of the time
when the encoder handles `op` there (`Instr.inScope`: its memory operand is in scope at 32 bits),
else 64. -/
def rndAwSse {w : AvxWidth} (op : AvxOperation w) : R Width := do
  if (Instr.avx .W32 w op).inScope && (← rnd 3) == 0 then return .W32 else return .W64

def rndRm (w : Width) : StateT Slots R (RegOrMem w) := do
  if (← (rnd 3 : R Nat)) == 0 then return .mem (← rndAddr) else return .reg (← rndReg w)

def rndImm (w : Width) : R Int64 := do
  let v ← rnd64
  match ← rnd 3 with
  | 0 => return Int64.ofBitVec ((v.truncate 8).signExtend 64)
  | 1 => return Int64.ofBitVec ((v.truncate w.bits).signExtend 64)
  | _ => return Int64.ofBitVec ((v.truncate (min 32 w.bits)).signExtend 64)

/-- The two-operand ALU operations, each `aluRows`-encoded. -/
def aluOps {w : Width} : Array (Dst w → Operand w → Operation w) :=
  #[.add, .sub, .adc, .sbb, .and, .or, .xor, .cmp]

/-- The parts of a two-operand ALU instruction, if it is one. -/
def aluParts {w : Width} : Operation w → Option ((Dst w → Operand w → Operation w) × Dst w × Operand w)
  | .add d s => some (.add, d, s) | .sub d s => some (.sub, d, s) | .adc d s => some (.adc, d, s)
  | .sbb d s => some (.sbb, d, s) | .and d s => some (.and, d, s) | .or d s => some (.or, d, s)
  | .xor d s => some (.xor, d, s) | .cmp d s => some (.cmp, d, s)
  | _ => none

instance {w : Width} : Inhabited (Dst w → Operand w → Operation w) := ⟨.add⟩
instance {w : AvxWidth} : Inhabited (AvxDst w → AvxRegOrMem w → AvxOperation w) := ⟨.padd .W32⟩

def rndCond : R CondCode :=
  pickR #[.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

/-- Vector register `r` at vector length `aw`. -/
def avxRegOf : (aw : AvxWidth) → RegMm → AvxReg aw
  | .W128, r => .xmm r
  | .W256, r => .ymm r
  | .W512, r => .zmm r

instance : Inhabited AvxWidth := ⟨.W128⟩

/-- A random instruction in scope, and the value each of its constants is to have. -/
def rndInstr : R (Instr × Slots) := go.run #[]
where
  go : StateT Slots R Instr := do
    match ← (rnd 10 : R Nat) with
    | 0 =>
      let w ← rndWidth
      let dst ← rndRm w
      let src : Operand w ← match ← (rnd 3 : R Nat) with
        | 0 => pure (.imm (← rndConst (← rndImm w)))
        | 1 => pure (.regOrMem (.reg (← rndReg w)))
        | _ => pure (.regOrMem (← rndRm w))
      return .regular (← rndAwOf (memOf? dst src)) w ((← pickR aluOps) dst src)
    | 1 =>
      let w ← rndWidth
      let o ← rndRm w
      match ← (rnd 17 : R Nat) with
      | 0 => return .regular (← rndAw o) w (.mul o)
      | 15 => return .regular (← rndAw o) w (.div o)
      | 16 => return .regular (← rndAw o) w (.idiv o)
      | 11 => return .regular (← rndAw o) w (.shlx (← rndReg w) o (← rndReg w))
      | 12 => return .regular (← rndAw o) w (.shrx (← rndReg w) o (← rndReg w))
      | 13 => return .regular (← rndAw o) w (.sarx (← rndReg w) o (← rndReg w))
      | 14 =>
        -- `rorx`: small counts (around 0, 32 and 64) most of the time, any byte, or out of range.
        let n : Int ← match ← (rnd 4 : R Nat) with
          | 0 => pure (← rnd 256 : Nat)
          | 1 => pure ((← rnd 140 : Nat) - 130)
          | _ => pure (← rnd 70 : Nat)
        return .regular (← rndAw o) w (.rorx (← rndReg w) o (← rndConst (Int64.ofInt n)))
      | 6 => return .regular (← rndAw o) w (.imul1 o)
      | 8 => return .regular (← rndAw o) w (.adcx (← rndReg w) o)
      | 9 => return .regular (← rndAw o) w (.adox (← rndReg w) o)
      | 10 => return .regular (← rndAw o) w (.mulx (← rndReg w) (← rndReg w) o)
      | 7 =>
        -- Two- and three-operand `imul`; shapes an assembler rejects are generated too.
        let b : Operand w ← match ← (rnd 3 : R Nat) with
          | 0 => pure (.imm (← rndConst (← rndImm w)))
          | 1 => pure (.regOrMem (.reg (← rndReg w)))
          -- Always memory here (a register source is drawn just above), so `imul r, m` is drawn
          -- often enough to reach a 32-bit address size too.
          | _ => pure (.regOrMem (.mem (← rndAddr)))
        if ← rndBool then
          let a : RegOrMem w := .reg (← rndReg w)
          return .regular (← rndAwOf (memOf? a b)) w (.imul none a b)
        else return .regular (← rndAwOf (memOf? o b)) w (.imul (some (.reg (← rndReg w))) o b)
      | 1 => return .regular (← rndAw o) w (.inc o)
      | 2 => return .regular (← rndAw o) w (.dec o)
      | 3 => return .regular (← rndAw o) w (.neg o)
      | 4 => return .regular (← rndAw o) w (.not o)
      | _ =>
        let b : Operand w ← match ← (rnd 3 : R Nat) with
          | 0 => pure (.imm (← rndConst (← rndImm w)))
          | 1 => pure (.regOrMem (.reg (← rndReg w)))
          | _ => pure (.regOrMem (← rndRm w))
        return .regular (← rndAwOf (memOf? o b)) w (.test o b)
    | 2 =>
      let k : Nat ← rnd 9
      let w ← if k < 2 then pickR #[.W16, .W32, .W64] else rndWidth
      let dst ← rndRm w
      -- Small counts (0, 1 and the operand sizes and their neighbours) most of the time.
      let n : Int ← match ← (rnd 4 : R Nat) with
        | 0 => pure (← rnd 256 : Nat)
        | 1 => pure ((← rnd 128 : Nat) - 128)
        | _ => pure (← rnd 34 : Nat)
      let count ← if (← rndBool) then pure .cl else pure (.imm8 (← rndConst (Int64.ofInt n)))
      match k with
      | 0 => return .regular (← rndAw dst) w (.shld dst (← rndReg w) count)
      | 1 => return .regular (← rndAw dst) w (.shrd dst (← rndReg w) count)
      | 2 => return .regular (← rndAw dst) w (.shl dst count)
      | 3 => return .regular (← rndAw dst) w (.shr dst count)
      | 4 => return .regular (← rndAw dst) w (.sar dst count)
      | 5 => return .regular (← rndAw dst) w (.rol dst count)
      | 6 => return .regular (← rndAw dst) w (.ror dst count)
      | 7 => return .regular (← rndAw dst) w (.rcl dst count)
      | _ => return .regular (← rndAw dst) w (.rcr dst count)
    | 3 =>
      if (← (rnd 5 : R Nat)) == 0 then return ← rndEvex
      if (← (rnd 5 : R Nat)) == 0 then return ← rndLogic
      if (← (rnd 8 : R Nat)) == 0 then return ← rndCmpMov
      if (← (rnd 3 : R Nat)) == 0 then return ← rndShift
      let d ← pickR (RegMm.all.extract 0 16)
      let src : AvxRegOrMem .W128 ← if (← rndBool) then pure (.mem (← rndAddr))
        else pure (.avx (.xmm (← pickR (RegMm.all.extract 0 16))))
      if (← (rnd 5 : R Nat)) == 0 then
        -- SSE2 `punpckl`/`punpckh` at every lane width.
        let n ← pickR #[Width.W8, .W16, .W32, .W64]
        let op : AvxOperation .W128 :=
          if (← rndBool) then .punpckl n (.avx (.xmm d)) src else .punpckh n (.avx (.xmm d)) src
        return .avx (← rndAwSse op) .W128 op
      if (← rndBool) then
        let op ← pickR (#[.padd .W32, .addps, .subps, .pshufb, .sha256msg1, .sha256msg2, .sha256rnds2] : Array (AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128))
        let op := op (.avx (.xmm d)) src
        return .avx (← rndAwSse op) .W128 op
      if (← rndBool) then
        let imm ← rndConst (Int64.ofNat (← rnd 256))
        let op : AvxOperation .W128 ← match ← (rnd 4 : R Nat) with
          | 0 => pure (.palignr (.avx (.xmm d)) src imm)
          | 1 => pure (.pshufd (.avx (.xmm d)) src imm)
          | 2 => pure (.pclmulqdq (.avx (.xmm d)) src imm)
          | _ => pure (.pblendw (.avx (.xmm d)) src imm)
        return .avx (← rndAwSse op) .W128 op
      -- An SSE move: from a register, a store half the time.
      let dst ← match src with
        | .avx _ => if (← rndBool) then pure (AvxRegOrMem.mem (← rndAddr)) else pure (.avx (.xmm d))
        | .mem _ => pure (.avx (.xmm d))
      match ← (rnd 8 : R Nat) with
      | 6 =>
        -- AVX `vmovd`/`vmovq`: into, out of, or between xmm registers.
        -- Any of the 32 xmm registers half the time (EVEX above `xmm15`). SSE2 `movd`/`movq`
        -- into or out of `xmm0`..`xmm15`.
        let n ← pickR #[Width.W32, Width.W64]
        let g : RegOrMem n ← if (← rndBool) then pure (.mem (← rndAddr)) else pure (.reg (.low (← pickR Reg64.all) n))
        let x := d
        let d ← if (← rndBool) then pickR RegMm.all else pure d
        match ← (rnd 6 : R Nat) with
        | 0 => return .avx (← rndAw g) .W128 (.vmovIn n (.xmm d) g)
        | 1 => return .avx (← rndAw g) .W128 (.vmovOut n g (.xmm d))
        | 4 => return .avx (← rndAw g) .W128 (.movToAvx n (.xmm x) g)
        | 5 => return .avx (← rndAw g) .W128 (.movFromAvx n g (.xmm x))
        | 2 => return .avx .W64 (if (← rndBool) then .W128 else .W256) .vzeroupper
        | _ =>
          let s ← if (← rndBool) then pickR RegMm.all else pickR (RegMm.all.extract 0 16)
          return .avx .W64 .W128 (.vmovq (.xmm d) (.xmm s))
      | 5 =>
        if (← rndBool) then
          -- AVX `vpsrld` by an immediate, from a register, on xmm or ymm.
          let s ← pickR (RegMm.all.extract 0 16)
          let imm ← rndConst (Int64.ofNat (← rnd 40))
          if (← rndBool) then return .avx .W64 .W128 (.vpsrl .W32 (.avx (.xmm d)) (.avx (.xmm s)) (.imm8 imm))
          return .avx .W64 .W256 (.vpsrl .W32 (.avx (.ymm d)) (.avx (.ymm s)) (.imm8 imm))
        if (← rndBool) then
          -- AVX `vpaddd` on xmm: the first source in `VEX.vvvv`.
          let a ← pickR (RegMm.all.extract 0 16)
          let op : AvxOperation .W128 := .vpadd .W32 (.avx (.xmm d)) (.avx (.xmm a)) src
          return .avx (← rndAwSse op) .W128 op
        else
          -- AVX `vpaddd` on ymm.
          let a ← pickR (RegMm.all.extract 0 16)
          let b : AvxRegOrMem .W256 ← if (← rndBool) then pure (.mem (← rndAddr))
            else pure (.avx (.ymm (← pickR (RegMm.all.extract 0 16))))
          let op : AvxOperation .W256 := .vpadd .W32 (.avx (.ymm d)) (.avx (.ymm a)) b
          return .avx (← rndAwSse op) .W256 op
      | 0 => return .avx (← rndAwSse (.movdqa dst src)) .W128 (.movdqa dst src)
      | 1 => return .avx (← rndAwSse (.movups dst src)) .W128 (.movups dst src)
      | 2 => return .avx (← rndAwSse (.movdqu dst src)) .W128 (.movdqu dst src)
      | 3 => return .avx (← rndAwSse (.movaps dst src)) .W128 (.movaps dst src)
      | 4 =>
        let op : AvxOperation .W128 := match ← (rnd 4 : R Nat) with
          | 0 => .vmovdqu dst src | 1 => .vmovups dst src | 2 => .vmovaps dst src | _ => .vmovdqa dst src
        return .avx (← rndAwSse op) .W128 op
      | _ =>
        -- A VEX move on ymm.
        let d ← pickR (RegMm.all.extract 0 16)
        let src : AvxRegOrMem .W256 ← if (← rndBool) then pure (.mem (← rndAddr))
          else pure (.avx (.ymm (← pickR (RegMm.all.extract 0 16))))
        let dst ← match src with
          | .avx _ => if (← rndBool) then pure (AvxRegOrMem.mem (← rndAddr)) else pure (.avx (.ymm d))
          | .mem _ => pure (.avx (.ymm d))
        let op : AvxOperation .W256 := match ← (rnd 4 : R Nat) with
          | 0 => .vmovdqu dst src | 1 => .vmovups dst src | 2 => .vmovaps dst src | _ => .vmovdqa dst src
        return .avx (← rndAwSse op) .W256 op
    | 4 =>
      let w ← rndWidth
      match ← (rnd 11 : R Nat) with
      | 0 | 1 =>
        if (← (rnd 2 : R Nat)) == 0 then
          -- Between the accumulator and an absolute address: the `moffs` forms (`A0`-`A3`).
          let m : AddrExpr := { base := none, idx := none, disp := ← rndConst (← rndMoffs) }
          let a : Reg w := .low .rax w
          return .regular .W64 w
            (if (← rndBool) then .mov (.reg a) (.regOrMem (.mem m)) else .mov (.mem m) (.regOrMem (.reg a)))
        let dst ← rndRm w
        let src : Operand w ← match ← (rnd 3 : R Nat) with
          | 0 => pure (.imm (← rndConst (← rndImm w)))
          | 1 => pure (.regOrMem (.reg (← rndReg w)))
          | _ => pure (.regOrMem (← rndRm w))
        let aw : Width ← if memInScope32 (memOf? dst src) && (← (rnd 3 : R Nat)) == 0 then pure .W32 else pure .W64
        return .regular aw w (.mov dst src)
      | 2 =>
        let w' ← pickR #[.W8, .W16, .W32]
        let src ← rndRm w'
        let d : Reg w ← rndReg w
        return .regular (← rndAw src) w (if (← rndBool) then .movsx (.reg d) src else .movzx (.reg d) src)
      | 3 =>
        let d ← rndReg w
        let m ← rndAddr
        return .regular (← rndAw (.mem (w := w) m)) w (.lea d m)
      | 4 =>
        let src ← rndRm w
        return .regular (← rndAw src) w (.cmovcc (← rndCond) (← rndReg w) src)
      | 5 =>
        let dst ← rndRm .W8
        return .regular (← rndAw dst) .W8 (.setcc (← rndCond) dst)
      | 6 => return .regular .W64 w (.bswap (← rndReg w))
      | 7 => return .regular .W64 w .cld
      | 8 =>
        -- `cbw`/`cwde`/`cdqe` or `cwd`/`cdq`/`cqo` (8 bits has no encoding; `placeConvert`
        -- chooses the sign bit).
        let w ← pickR #[Width.W16, .W32, .W64]
        return .regular .W64 w (if (← rndBool) then .cbw else .cwd)
      | 9 =>
        -- `movbe` between a register and memory, either way; a quarter of the time between two
        -- registers, which has no encoding.
        let r : RegOrMem w := .reg (← rndReg w)
        let m : RegOrMem w ←
          if (← (rnd 4 : R Nat)) == 0 then pure (.reg (← rndReg w)) else pure (.mem (← rndAddr))
        let aw ← rndAw m
        return .regular aw w (if (← rndBool) then .movbe r m else .movbe m r)
      | _ => return .regular .W64 w .std
    | 5 =>
      -- Stack operations and near branches; widths an assembler rejects are generated too.
      let w ← rndWidth
      match ← (rnd 6 : R Nat) with
      | 0 =>
        let src : Operand w ← match ← (rnd 3 : R Nat) with
          | 0 => pure (.imm (← rndConst (← rndImm w)))
          | _ => pure (.regOrMem (← rndRm w))
        let aw ← match src with | .regOrMem o => rndAw o | .imm _ => pure .W64
        return .regular aw w (.push src)
      | 1 =>
        let dst ← rndRm w
        return .regular (← rndAw dst) w (.pop dst)
      | 2 => return .regular .W64 .W64 .ret
      | k =>
        let t : RelRegOrMem ← match ← (rnd 3 : R Nat) with
          | 0 => pure (.rel (← rndConst (Int64.ofInt (← rndRel)) .branch))
          | 1 => pure (.reg (.low (← pickR Reg64.all) .W64))
          | _ => pure (.mem (← rndAddr))
        let aw ← match t with | .mem m => rndAw (.mem m : RegOrMem .W64) | _ => pure .W64
        return .regular aw .W64 (if k == 3 then .call t else .jmp t)
    | 6 => return .regular .W64 (← rndWidth) .nop
    | 7 =>
      let w ← rndWidth
      let rep ← rndBool
      let aw := if (← rnd 4) == 0 then Width.W32 else .W64
      return .regular aw w (if (← rndBool) then .movs rep else .stos rep)
    | 8 => if (← rndBool) then rndBmi else rndBits
    | _ =>
      if (← (rnd 3 : R Nat)) == 0 then
        -- `jrcxz` (`E3 cb`) or, at a 32-bit address size, `jecxz` (`67 E3 cb`): `rel8` only, so
        -- targets near either end of its range and beyond it (`placeJrcxz` chooses `rcx`).
        let _ ← rndConst (Int64.ofInt (← rndRel8)) .branch
        let aw := if (← rndBool) then Width.W32 else .W64
        return .regular aw .W64 (.jrcxz "L0")
      if (← (rnd 2 : R Nat)) == 0 then
        -- `loop`, `loope`, `loopne` (`E2`/`E1`/`E0 cb`), with a `67` at a 32-bit address size
        -- (`loopl`): `rel8` only, like `jrcxz` (`placeLoop` chooses `rcx`).
        let _ ← rndConst (Int64.ofInt (← rndRel8)) .branch
        let aw := if (← rndBool) then Width.W32 else .W64
        let c : Option ZfCond ← match ← (rnd 3 : R Nat) with
          | 0 => pure none
          | 1 => pure (some .e)
          | _ => pure (some .ne)
        return .regular aw .W64 (.loop c "L0")
      let _ ← rndConst (Int64.ofInt (← rndRel)) .branch
      return .regular .W64 .W64 (.jcc (← rndCond) "L0")
  /-- A `rel8` branch offset: in range (half of the time within 4 of either end), or out of it by
  16 to 23 at either end, more than an instruction's length, as `encodingLines` needs. -/
  rndRel8 : R Int := do
    match ← (rnd 4 : R Nat) with
    | 0 => pure ((← rnd 256 : Nat) - 128)
    | 1 =>
      let d : Nat ← rnd 4
      pure (if (← rndBool) then 127 - (d : Int) else -128 + (d : Int))
    | _ =>
      let d : Nat ← rnd 8
      pure (if (← rndBool) then 143 + (d : Int) else -144 - (d : Int))
  /-- `tzcnt`, `lzcnt`, `popcnt`, `bsf`, `bsr`, `bt`, `bts`, `btr`, `btc` and `xchg`; widths an assembler
  rejects are generated too. A bit test's register bit offset into memory is chosen by `placeBitOffset`. -/
  rndBits : StateT Slots R Instr := do
    let w ← rndWidth
    match ← (rnd 6 : R Nat) with
    | 0 | 1 =>
      let src ← rndRm w
      let d ← rndReg w
      let op : Operation w := match ← (rnd 5 : R Nat) with
        | 0 => .tzcnt d src
        | 1 => .lzcnt d src
        | 2 => .popcnt d src
        | 3 => .bsf d src
        | _ => .bsr d src
      return .regular (← rndAw src) w op
    | 2 | 3 =>
      let w ← pickR #[.W16, .W32, .W64]
      let dst ← rndRm w
      let src : Operand w ← if (← rndBool) then pure (.regOrMem (.reg (← rndReg w))) else
        -- Offsets below and above the operand size, and negative ones (the assembler takes -128 to
        -- 255, as a byte).
        let n : Int ← match ← (rnd 3 : R Nat) with
          | 0 => pure (← rnd 256 : Nat)
          | 1 => pure ((← rnd 128 : Nat) - 128)
          | _ => pure (← rnd 70 : Nat)
        pure (.imm (← rndConst (Int64.ofInt n)))
      let op : Operation w := match ← (rnd 4 : R Nat) with
        | 0 => .bt dst src
        | 1 => .bts dst src
        | 2 => .btr dst src
        | _ => .btc dst src
      return .regular (← rndAwOf (memOf? dst src)) w op
    | _ =>
      -- The accumulator often, on either side or both, for the `90+r` forms.
      let acc : Reg w := .low .rax w
      -- Register destinations only: with memory the exchange locks, which is out of scope (GAP-3).
      let dst ← if (← (rnd 3 : R Nat)) == 0 then pure (RegOrMem.reg acc) else pure (.reg (← rndReg w))
      let src ← if (← (rnd 3 : R Nat)) == 0 then pure acc else rndReg w
      return .regular .W64 w (.xchg dst src)
  /-- The BMI1 and BMI2 bit operations (`andn`, `bextr`, `blsi`, `blsmsk`, `blsr`, `bzhi`, `pdep`,
  `pext`), mostly at 32 and 64 bits, the widths with an encoding; a quarter of the time every
  register is the same one. `placeBmi` chooses interesting operand values. -/
  rndBmi : StateT Slots R Instr := do
    let w ← if (← (rnd 8 : R Nat)) == 0 then pickR #[.W8, .W16] else pickR #[.W32, .W64]
    let d ← rndReg w
    let same := (← (rnd 4 : R Nat)) == 0
    let v ← if same then pure d else rndReg w
    let src : RegOrMem w ← if (← rndBool) then pure (.mem (← rndAddr))
      else if same then pure (.reg d) else pure (.reg (← rndReg w))
    let op : Operation w := match ← (rnd 8 : R Nat) with
      | 0 => .andn d v src
      | 1 => .bextr d src v
      | 2 => .blsi d src
      | 3 => .blsmsk d src
      | 4 => .blsr d src
      | 5 => .bzhi d src v
      | 6 => .pdep d v src
      | _ => .pext d v src
    return .regular (← rndAw src) w op
  /-- An AVX-512 instruction, or `vmovups`, with any of the 32 vector registers at any vector
  length (EVEX where VEX does not reach). -/
  rndEvex : StateT Slots R Instr := do
    let aw ← pickR #[AvxWidth.W128, .W256, .W512]
    let d := avxRegOf aw (← pickR RegMm.all)
    let src : AvxRegOrMem aw ← if (← rndBool) then pure (.mem (← rndAddr))
      else pure (.avx (avxRegOf aw (← pickR RegMm.all)))
    match ← (rnd 6 : R Nat) with
    | 4 | 5 => rndPerm aw
    | 0 | 1 =>
      let dst ← match src with
        | .avx _ => if (← rndBool) then pure (AvxRegOrMem.mem (← rndAddr)) else pure (.avx d)
        | .mem _ => pure (.avx d)
      let op : AvxOperation aw := match ← (rnd 6 : R Nat) with
        | 5 => .vmovdqu dst src
        | 0 => .vmovdqu32 dst src
        | 1 => .vmovdqa32 dst src
        | 2 => .vmovaps dst src
        | 3 => .vmovdqa dst src
        | _ => .vmovups dst src
      return .avx (← rndAwSse op) aw op
    | 2 =>
      let a := avxRegOf aw (← pickR RegMm.all)
      if (← rndBool) then
        let op := AvxOperation.vpadd .W32 (.avx d) (.avx a) src
        return .avx (← rndAwSse op) aw op
      let n : Width := if (← rndBool) then .W32 else .W64
      let op := AvxOperation.vpternlog n (.avx d) (.avx a) src (← rndConst (Int64.ofNat (← rnd 256)))
      return .avx (← rndAwSse op) aw op
    | _ =>
      if (← rndBool) then
        let op : AvxOperation aw := .vpsrl .W32 (.avx d) src (.imm8 (← rndConst (Int64.ofNat (← rnd 40))))
        return .avx (← rndAwSse op) aw op
      let op := AvxOperation.vpror .W32 (.avx d) src (← rndConst (Int64.ofNat (← rnd 256)))
      return .avx (← rndAwSse op) aw op
  /-- An immediate shift or rotate count for lane width `n`: around the lane width, any byte, a
  negative byte, or out of range by more than an instruction's length (`encodingLines`). -/
  rndShiftImm (n : Width) : R Int := do
    match ← (rnd 6 : R Nat) with
    | 0 => pure (← rnd 256 : Nat)
    | 1 => pure ((← rnd 128 : Nat) - 128)
    | 2 => if (← rndBool) then pure (272 + (← rnd 64 : Nat)) else pure (-144 - (← rnd 64 : Nat))
    | _ => pure ((n.bits : Int) - 2 + (← rnd 5 : Nat))
  /-- A packed logical shift (`psll`, `psrl`, `vpsll`, `vpsrl`) or rotate (`vpror`) at every lane
  width (bytes, and words for `vpror`, have no encoding), by an immediate (`rndShiftImm`), an xmm
  register or memory (`placeShiftCount` chooses those counts). Legacy SSE on `xmm0`..`xmm15` most of
  the time; VEX/EVEX on registers 0 to 15 half the time (VEX where it reaches), any of the 32 else,
  with a memory source a quarter of the time (EVEX by an immediate; no encoding by a register or
  memory count). -/
  rndShift : StateT Slots R Instr := do
    let n ← pickR #[Width.W8, .W16, .W16, .W32, .W32, .W64, .W64]
    let k : Nat ← rnd 8
    let low ← if k < 2 then pure ((← (rnd 8 : R Nat)) != 0) else rndBool
    let reg : R RegMm := if low then pickR (RegMm.all.extract 0 16) else pickR RegMm.all
    let count : AvxShiftCount ← match ← (rnd 3 : R Nat) with
      | 0 => pure (.imm8 (← rndConst (Int64.ofInt (← rndShiftImm n))))
      | 1 => pure (.regOrMem (.avx (.xmm (← reg))))
      | _ => pure (.regOrMem (.mem (← rndAddr)))
    if k < 2 then
      let d : AvxDst .W128 := .avx (.xmm (← reg))
      let op : AvxOperation .W128 := if k == 0 then .psll n d count else .psrl n d count
      return .avx (← rndAwSse op) .W128 op
    let aw ← pickR #[AvxWidth.W128, .W256, .W512]
    let d : AvxDst aw := .avx (avxRegOf aw (← reg))
    let src : AvxRegOrMem aw ← if (← (rnd 4 : R Nat)) == 0 then pure (.mem (← rndAddr))
      else pure (.avx (avxRegOf aw (← reg)))
    let op : AvxOperation aw ← match k with
      | 2 | 3 => pure (.vpsll n d src count)
      | 4 | 5 => pure (.vpsrl n d src count)
      | _ =>
        let n ← pickR #[Width.W16, .W32, .W64, .W64]
        pure (.vpror n d src (← rndConst (Int64.ofInt (← rndShiftImm n))))
    return .avx (← rndAwSse op) aw op
  /-- `padd`, `pand`, `pandn`, `por`, `pxor`, `pcmpeq` (legacy SSE2, SSE4.1 `pcmpeqq`) and `vpadd`,
  `vpand`, `vpandn`, `vpor`, `vpxor`, `vpcmpeq` (VEX and EVEX), at every lane width. Registers 0 to
  15 (where the legacy and VEX forms reach) half the time, any of the 32 otherwise (EVEX `vpadd`);
  the VEX-only `vpand` family and `vpcmpeq` also at zmm, which no assembler encodes. -/
  rndLogic : StateT Slots R Instr := do
    let low ← rndBool
    let reg : R RegMm := if low then pickR (RegMm.all.extract 0 16) else pickR RegMm.all
    let n ← pickR #[Width.W8, .W16, .W32, .W64]
    let mem ← rndBool
    if (← rndBool) then
      let d ← reg
      let src : AvxRegOrMem .W128 ← if mem then pure (.mem (← rndAddr)) else pure (.avx (.xmm (← reg)))
      let op : AvxOperation .W128 := match ← (rnd 5 : R Nat) with
        | 0 => .pand (.avx (.xmm d)) src
        | 1 => .pandn (.avx (.xmm d)) src
        | 2 => .por (.avx (.xmm d)) src
        | 3 => .pxor (.avx (.xmm d)) src
        | 4 => .pcmpeq n (.avx (.xmm d)) src
        | _ => .padd n (.avx (.xmm d)) src
      return .avx (← rndAwSse op) .W128 op
    let aw ← pickR #[AvxWidth.W128, .W256, .W512]
    let d := avxRegOf aw (← reg)
    let a := avxRegOf aw (← reg)
    let src : AvxRegOrMem aw ← if mem then pure (.mem (← rndAddr)) else pure (.avx (avxRegOf aw (← reg)))
    let op : AvxOperation aw := match ← (rnd 7 : R Nat) with
      | 0 => .vpand (.avx d) (.avx a) src
      | 1 => .vpandn (.avx d) (.avx a) src
      | 2 => .vpor (.avx d) (.avx a) src
      | 3 => .vpxor (.avx d) (.avx a) src
      | 4 => .vpcmpeq n (.avx d) (.avx a) src
      | _ => .vpadd n (.avx d) (.avx a) src
    return .avx (← rndAwSse op) aw op
  /-- SSE2 `movd`/`movq` into or out of an xmm register (`xmm0`..`xmm15` but one time in eight,
  where only EVEX `vmovd`/`vmovq` reach), from or to a 32- or 64-bit register or memory, and
  `pcmpeq` (legacy) and `vpcmpeq` (VEX; at zmm one time in eight, which no assembler encodes) at
  every lane width. -/
  rndCmpMov : StateT Slots R Instr := do
    let reg : R RegMm := do
      if (← (rnd 8 : R Nat)) == 0 then pickR RegMm.all else pickR (RegMm.all.extract 0 16)
    let n ← pickR #[Width.W8, .W16, .W32, .W64]
    match ← (rnd 4 : R Nat) with
    | 0 | 1 =>
      let n ← pickR #[Width.W32, Width.W64]
      let g : RegOrMem n ← if (← rndBool) then pure (.mem (← rndAddr)) else pure (.reg (.low (← pickR Reg64.all) n))
      let x ← reg
      if (← rndBool) then return .avx (← rndAw g) .W128 (.movToAvx n (.xmm x) g)
      return .avx (← rndAw g) .W128 (.movFromAvx n g (.xmm x))
    | 2 =>
      let d ← reg
      let src : AvxRegOrMem .W128 ← if (← rndBool) then pure (.mem (← rndAddr)) else pure (.avx (.xmm (← reg)))
      let op : AvxOperation .W128 := .pcmpeq n (.avx (.xmm d)) src
      return .avx (← rndAwSse op) .W128 op
    | _ =>
      let aw ← pickR #[AvxWidth.W128, .W256, .W128, .W256, .W128, .W256, .W128, .W512]
      let d := avxRegOf aw (← reg)
      let a := avxRegOf aw (← reg)
      let src : AvxRegOrMem aw ← if (← rndBool) then pure (.mem (← rndAddr)) else pure (.avx (avxRegOf aw (← reg)))
      let op : AvxOperation aw := .vpcmpeq n (.avx d) (.avx a) src
      return .avx (← rndAwSse op) aw op
  /-- `vpshufb`, `vshufps`, `vpclmulqdq`, `vpermi2`, `vperm` at vector length `aw` (registers 0 to
  15 half the time, where `vpshufb`, `vshufps`, `vpclmulqdq` and `vpermd` on ymm have VEX
  encodings), or `vinserti64x4` (zmm, with a ymm or 256-bit memory source). -/
  rndPerm (aw : AvxWidth) : StateT Slots R Instr := do
    let low ← rndBool
    let reg : R RegMm := if low then pickR (RegMm.all.extract 0 16) else pickR RegMm.all
    let d ← reg
    let a ← reg
    let mem ← rndBool
    let b ← reg
    let imm ← rndConst (Int64.ofNat (← rnd 256))
    let n ← pickR #[Width.W8, .W16, .W32, .W64]
    match ← (rnd 14 : R Nat) with
    | 4 =>
      let src : AvxRegOrMem .W256 ← if mem then pure (.mem (← rndAddr)) else pure (.avx (.ymm b))
      let op := AvxOperation.vinserti64x4 (.avx (.zmm d)) (.avx (.zmm a)) src imm
      return .avx (← rndAwSse op) .W512 op
    | 8 =>
      -- AVX2 `vperm2i128` (ymm only; registers 16 to 31, which it cannot encode, half the time).
      let src : AvxRegOrMem .W256 ← if mem then pure (.mem (← rndAddr)) else pure (.avx (.ymm b))
      let op := AvxOperation.vperm2i128 (.avx (.ymm d)) (.avx (.ymm a)) src imm
      return .avx (← rndAwSse op) .W256 op
    | k =>
      let src : AvxRegOrMem aw ← if mem then pure (.mem (← rndAddr)) else pure (.avx (avxRegOf aw b))
      let (dst, x) : AvxDst aw × AvxRegOrMem aw := (.avx (avxRegOf aw d), .avx (avxRegOf aw a))
      let op : AvxOperation aw := match k with
        | 0 => .vpshufb dst x src
        | 1 => .vshufps dst x src imm
        | 2 | 5 => .vpermi2 n dst x src
        | 6 | 9 => .vpunpckl n dst x src
        | 7 | 10 => .vpunpckh n dst x src
        | 11 | 12 => .vperm n dst x src
        | 13 => .vpclmulqdq dst x src imm
        | _ => .vpermi2 .W32 dst x src
      return .avx (← rndAwSse op) aw op
  /-- A branch offset: in range, at either end of it, or out of range by more than any
  instruction's length. -/
  rndRel : R Int := do
    match ← (rnd 4 : R Nat) with
    | 0 => pure ((← rnd 256 : Nat) - 128)
    | 1 => pure ((← rnd 65536 : Nat) - 32768)
    | 2 => pure ((← rnd 2 : Nat) * 2 ^ 31 - 2 ^ 31 + (← rnd 4096 : Nat))
    | _ => do
      let k : Nat ← rnd 4096
      pure (if (← rndBool) then 2 ^ 31 + 16 + k else -(2 ^ 31) - 16 - k)

/-- A source of test instructions. `rndInstr` is the differential test's own; Kraken's fuzzer
(`gen_ctors%`, `KrakenRunnerX64.lean`) is another, fed in by
`bugfinders/KrakenSDM/tool/fuzz-feed.lean`, so that a shape goes unchecked only if both generators
miss it. -/
structure Source where
  /-- The instruction for the test with this index. -/
  gen : Nat → R (Instr × Slots)
  /-- The generator draws every constructor, so one that is not mapped (`opCoverage`) is counted
  rather than a harness failure. -/
  allCtors : Bool := false

def ownSource : Source := { gen := fun _ => rndInstr }

def AddrExpr.ofInstr : Instr → Option AddrExpr
  | .regular _ _ (.mul (.mem m)) | .regular _ _ (.shld (.mem m) _ _)
  | .regular _ _ (.shrd (.mem m) _ _) | .regular _ _ (.shl (.mem m) _) | .regular _ _ (.shr (.mem m) _)
  | .regular _ _ (.sar (.mem m) _) | .regular _ _ (.rol (.mem m) _) | .regular _ _ (.ror (.mem m) _)
  | .regular _ _ (.rcl (.mem m) _) | .regular _ _ (.rcr (.mem m) _)
  | .regular _ _ (.imul1 (.mem m)) | .regular _ _ (.imul _ (.mem m) _)
  | .regular _ _ (.div (.mem m)) | .regular _ _ (.idiv (.mem m))
  | .regular _ _ (.adcx _ (.mem m)) | .regular _ _ (.adox _ (.mem m)) | .regular _ _ (.mulx _ _ (.mem m))
  | .regular _ _ (.rorx _ (.mem m) _) | .regular _ _ (.shlx _ (.mem m) _) | .regular _ _ (.shrx _ (.mem m) _)
  | .regular _ _ (.sarx _ (.mem m) _)
  | .regular _ _ (.andn _ _ (.mem m)) | .regular _ _ (.bextr _ (.mem m) _) | .regular _ _ (.blsi _ (.mem m))
  | .regular _ _ (.blsmsk _ (.mem m)) | .regular _ _ (.blsr _ (.mem m)) | .regular _ _ (.bzhi _ (.mem m) _)
  | .regular _ _ (.pdep _ _ (.mem m)) | .regular _ _ (.pext _ _ (.mem m))
  | .regular _ _ (.imul _ _ (.regOrMem (.mem m)))
  | .regular _ _ (.inc (.mem m)) | .regular _ _ (.dec (.mem m)) | .regular _ _ (.neg (.mem m))
  | .regular _ _ (.not (.mem m)) | .regular _ _ (.test (.mem m) _) | .regular _ _ (.test _ (.regOrMem (.mem m)))
  | .avx _ _ (.padd _ _ (.mem m)) | .avx _ _ (.movdqa _ (.mem m)) | .avx _ _ (.movdqa (.mem m) _)
  | .avx _ _ (.movups _ (.mem m)) | .avx _ _ (.movups (.mem m) _)
  | .avx _ _ (.movaps _ (.mem m)) | .avx _ _ (.movaps (.mem m) _)
  | .avx _ _ (.movdqu _ (.mem m)) | .avx _ _ (.movdqu (.mem m) _)
  | .avx _ _ (.vmovdqu _ (.mem m)) | .avx _ _ (.vmovdqu (.mem m) _)
  | .avx _ _ (.vmovups _ (.mem m)) | .avx _ _ (.vmovups (.mem m) _)
  | .avx _ _ (.vmovaps _ (.mem m)) | .avx _ _ (.vmovaps (.mem m) _)
  | .avx _ _ (.vmovdqa _ (.mem m)) | .avx _ _ (.vmovdqa (.mem m) _)
  | .avx _ _ (.vmovIn _ _ (.mem m)) | .avx _ _ (.vmovOut _ (.mem m) _)
  | .avx _ _ (.movToAvx _ _ (.mem m)) | .avx _ _ (.movFromAvx _ (.mem m) _)
  | .avx _ _ (.pcmpeq _ _ (.mem m)) | .avx _ _ (.vpcmpeq _ _ _ (.mem m))
  | .avx _ _ (.vpadd _ _ _ (.mem m))
  | .avx _ _ (.pand _ (.mem m)) | .avx _ _ (.pandn _ (.mem m)) | .avx _ _ (.por _ (.mem m))
  | .avx _ _ (.pxor _ (.mem m)) | .avx _ _ (.vpand _ _ (.mem m)) | .avx _ _ (.vpandn _ _ (.mem m))
  | .avx _ _ (.vpor _ _ (.mem m)) | .avx _ _ (.vpxor _ _ (.mem m))
  | .avx _ _ (.vmovdqu32 _ (.mem m)) | .avx _ _ (.vmovdqu32 (.mem m) _)
  | .avx _ _ (.vmovdqa32 _ (.mem m)) | .avx _ _ (.vmovdqa32 (.mem m) _)
  | .avx _ _ (.vpternlog _ _ _ (.mem m) _) | .avx _ _ (.vpror _ _ (.mem m) _) | .avx _ _ (.vpsrl _ _ (.mem m) _)
  | .avx _ _ (.vpsll _ _ (.mem m) _)
  | .avx _ _ (.vpsrl _ _ _ (.regOrMem (.mem m))) | .avx _ _ (.vpsll _ _ _ (.regOrMem (.mem m)))
  | .avx _ _ (.psll _ _ (.regOrMem (.mem m))) | .avx _ _ (.psrl _ _ (.regOrMem (.mem m)))
  | .avx _ _ (.palignr _ (.mem m) _) | .avx _ _ (.pblendw _ (.mem m) _)
  | .avx _ _ (.pclmulqdq _ (.mem m) _) | .avx _ _ (.vpclmulqdq _ _ (.mem m) _)
  | .avx _ _ (.addps _ (.mem m)) | .avx _ _ (.subps _ (.mem m)) => some m
  | .avx _ _ (.vpshufb _ _ (.mem m)) | .avx _ _ (.vshufps _ _ (.mem m) _) | .avx _ _ (.vpermi2 _ _ _ (.mem m))
  | .avx _ _ (.vperm _ _ _ (.mem m))
  | .avx _ _ (.vinserti64x4 _ _ (.mem m) _) => some m
  | .avx _ _ (.vpunpckl _ _ _ (.mem m)) | .avx _ _ (.vpunpckh _ _ _ (.mem m)) | .avx _ _ (.vperm2i128 _ _ (.mem m) _)
  | .avx _ _ (.punpckl _ _ (.mem m)) | .avx _ _ (.punpckh _ _ (.mem m)) => some m
  | .avx _ _ (.pshufd _ (.mem m) _) | .avx _ _ (.pshufb _ (.mem m)) => some m
  | .avx _ _ (.sha256msg1 _ (.mem m)) | .avx _ _ (.sha256msg2 _ (.mem m))
  | .avx _ _ (.sha256rnds2 _ (.mem m)) => some m
  | .regular _ _ (.mov (.mem m) _) | .regular _ _ (.mov _ (.regOrMem (.mem m)))
  | .regular _ _ (.movsx _ (.mem m)) | .regular _ _ (.movzx _ (.mem m)) | .regular _ _ (.lea _ m)
  | .regular _ _ (.movbe (.mem m) _) | .regular _ _ (.movbe _ (.mem m))
  | .regular _ _ (.cmovcc _ _ (.mem m)) | .regular _ _ (.setcc _ (.mem m)) => some m
  | .regular _ _ (.tzcnt _ (.mem m)) | .regular _ _ (.lzcnt _ (.mem m)) | .regular _ _ (.popcnt _ (.mem m))
  | .regular _ _ (.bsf _ (.mem m)) | .regular _ _ (.bsr _ (.mem m)) | .regular _ _ (.btc (.mem m) _) | .regular _ _ (.xchg (.mem m) _) => some m
  | .regular _ _ (.bt (.mem m) _) | .regular _ _ (.bts (.mem m) _) | .regular _ _ (.btr (.mem m) _) => some m
  | .regular _ _ (.push (.regOrMem (.mem m))) | .regular _ _ (.pop (.mem m))
  | .regular _ _ (.jmp (.mem m)) | .regular _ _ (.call (.mem m)) => some m
  | .regular _ _ op => match aluParts op with
    | some (_, .mem m, _) | some (_, _, .regOrMem (.mem m)) => some m
    | _ => none
  | _ => none

/-- The address size of `i`. -/
def _root_.Kraken.X64.Instr.addrWidth : Instr → Width
  | .regular aw _ _ | .avx aw _ _ => aw

/-- Point a memory operand into the data memory, most of the time: choose the base register's
value (or, without a base, the index register's) so that the address lands at a random offset,
aligned to 16 half of the time. An absolute address is aimed when drawn (`rndAbs`). At a 32-bit
address size only the low halves count, so the register set gets random upper bits. -/
def placeMemory (i : Instr) (val : Val) (s : MachineData) : R MachineData := do
  let some ⟨base, idx, disp⟩ := AddrExpr.ofInstr i | return s
  let d := val disp
  if (← rnd 8) == 0 then return s
  let off ← if (← rndBool) then pure (16 * (← rnd (memSize / 16 - 1))) else rnd (memSize - 16)
  let target := memBase + BitVec.ofNat 64 off - d.toBitVec
  let upper ← if i.addrWidth == .W32 then pure (BitVec.ofNat 64 ((← rnd (2 ^ 32)) * 2 ^ 32)) else pure 0
  match base, idx with
  | some (.reg b), none => return { s with regs := s.regs.set64 b (target + upper) }
  | some (.reg b), some ⟨r, sc⟩ =>
    if r == b then return s
    let v := target - s.regs.get64 r * BitVec.ofNat 64 sc.bytes
    return { s with regs := s.regs.set64 b (v + upper) }
  | none, some ⟨r, sc⟩ =>
    -- The index times the scale must give `target`: round it up to a multiple of the scale.
    let k := sc.bytes
    let t := target + BitVec.ofNat 64 ((k - target.toNat % k) % k)
    return { s with regs := s.regs.set64 r (t / BitVec.ofNat 64 k + upper) }
  | _, _ => return s

/-- Whether `i` uses the stack. -/
def usesStack : Instr → Bool
  | .regular _ _ (.push _) | .regular _ _ (.pop _) | .regular _ _ (.call _) | .regular _ _ .ret => true
  | _ => false

/-- Point `rsp` into the data memory, most of the time, if `i` uses the stack: 8-aligned, with
room for a push below and a pop above. -/
def placeStack (i : Instr) (s : MachineData) : R MachineData := do
  if !usesStack i || (← rnd 8) == 0 then return s
  let off := 8 * (1 + (← rnd (memSize / 8 - 2)))
  return { s with regs := s.regs.set64 .rsp (memBase + BitVec.ofNat 64 off) }

/-- A branch target, canonical most of the time (GAP-1 otherwise), and away from the code. -/
def rndTarget : R (BitVec 64) := do
  if (← rnd 8) == 0 then return (← rnd64) ||| (1 <<< 63 : BitVec 64) ^^^ (1 <<< 50 : BitVec 64)
  return codeBase + 0x10000 + BitVec.ofNat 64 (← rnd 0x10000)

/-- `s` with the 8 bytes of `v` at `a`, if they are in the data memory. -/
def store8 (s : MachineData) (a v : BitVec 64) : MachineData :=
  if (a - memBase).toNat + 8 ≤ memSize then
    { s with dmem := (List.range 8).foldl (fun m j =>
        m.insert (a + BitVec.ofNat 64 j) ((v >>> (8 * j)).toNat.toUInt8)) s.dmem }
  else s

/-- The address `m` names in `s`, for an instruction ending at `upper`, at address size `aw`. -/
def eaOf (aw : Width) (val : Val) (s : MachineData) (upper : BitVec 64) (m : AddrExpr) : Option (BitVec 64) := do
  let d := (val m.disp).toBitVec
  let b := match m.base with
    | some .rip => upper
    | some (.reg r) => s.regs.get64 r
    | none => 0
  let x := match m.idx with
    | some ⟨r, sc⟩ => s.regs.get64 r * BitVec.ofNat 64 sc.bytes
    | none => 0
  return if aw == .W32 then (b + x + d).setWidth 32 |>.setWidth 64 else b + x + d

/-- Give an indirect branch or `ret` a target (`rndTarget`): in its register, in its memory
operand, or on top of the stack. -/
def placeTarget (i : Instr) (val : Val) (upper : BitVec 64) (s : MachineData) : R MachineData := do
  let t ← rndTarget
  match i with
  | .regular _ _ (.jmp (.reg (.low r _))) | .regular _ _ (.call (.reg (.low r _))) =>
    return if r == .rsp then s else { s with regs := s.regs.set64 r t }
  | .regular _ _ (.jmp (.mem m)) | .regular _ _ (.call (.mem m)) =>
    return match eaOf i.addrWidth val s upper m with | some a => store8 s a t | none => s
  | .regular _ _ .ret => return store8 s (s.regs.get64 .rsp) t
  | _ => return s

/-- Point a string instruction's `rsi` and `rdi` into the data memory, most of the time, and give
a `rep` a small count (up to 40, and zero a quarter of the time), so that it ends. At a 32-bit address size only the low halves
count, so the upper halves get random bits. -/
def placeString (i : Instr) (s : MachineData) : R MachineData := do
  let (aw, rep) ← match i with
    | .regular aw _ (.movs rep) | .regular aw _ (.stos rep) => pure (aw, rep)
    | _ => return s
  let upper : R (BitVec 64) := do
    if aw == .W32 then return BitVec.ofNat 64 ((← rnd (2 ^ 32)) * 2 ^ 32) else return 0
  let count ← if (← rnd 4) == 0 then pure 0 else rnd 41
  let rcx := (← upper) + BitVec.ofNat 64 count
  let s := if rep then { s with regs := s.regs.set64 .rcx rcx } else s
  if (← rnd 8) == 0 then return s
  let rsi := (← upper) + memBase + BitVec.ofNat 64 (← rnd memSize)
  let rdi := (← upper) + memBase + BitVec.ofNat 64 (← rnd memSize)
  return { s with regs := (s.regs.set64 .rsi rsi).set64 .rdi rdi }

/-- Give `jrcxz`/`jecxz` an `rcx` that is often zero, so that both outcomes are seen: zero, zero in
the low 32 bits only (taken by `jecxz` but not `jrcxz`), nonzero only in the low 32 bits, or
random. -/
def placeJrcxz (i : Instr) (s : MachineData) : R MachineData := do
  let .regular _ _ (.jrcxz _) := i | return s
  let hi := BitVec.ofNat 64 ((1 + (← rnd (2 ^ 32 - 1))) * 2 ^ 32)
  let lo := BitVec.ofNat 64 (1 + (← rnd (2 ^ 32 - 1)))
  let rcx ← match ← (rnd 4 : R Nat) with
    | 0 => pure 0
    | 1 => pure hi
    | 2 => pure lo
    | _ => pure (s.regs.get64 .rcx)
  return { s with regs := s.regs.set64 .rcx rcx }

/-- Give `loop`/`loope`/`loopne` an `rcx` that often makes the decremented count zero, or zero in
the low 32 bits only: one (taken at neither size), one in the low 32 bits with upper bits set
(taken at a 64-bit address size only), zero (wraps to all ones), zero in the low 32 bits only
(wraps in the low half at a 32-bit address size), nonzero only in the low 32 bits, or random. The
random `RFLAGS` gives ZF both ways. -/
def placeLoop (i : Instr) (s : MachineData) : R MachineData := do
  let .regular _ _ (.loop _ _) := i | return s
  let hi := BitVec.ofNat 64 ((1 + (← rnd (2 ^ 32 - 1))) * 2 ^ 32)
  let lo := BitVec.ofNat 64 (1 + (← rnd (2 ^ 32 - 1)))
  let rcx ← match ← (rnd 6 : R Nat) with
    | 0 => pure 1
    | 1 => pure (hi + 1)
    | 2 => pure 0
    | 3 => pure hi
    | 4 => pure lo
    | _ => pure (s.regs.get64 .rcx)
  return { s with regs := s.regs.set64 .rcx rcx }

/-- For `bt`, `bts`, `btr` and `btc` into memory with a register bit offset (bit-string addressing,
`Calculate_Bit_Offset`):
most of the time, choose the offset so that the word it selects lies in the data memory. The
offset may be negative or large: half of the time the base register is moved away by up to the
offset's range and the offset brings the address back. At a 32-bit address size the sums wrap
at 32 bits on both sides. Otherwise the offset stays random, and both sides should fault alike. -/
def bitOffsetMem? : Instr → Option (Width × Width × AddrExpr × Reg64)
  | .regular aw w (.bt (.mem m) (.regOrMem (.reg (.low r _))))
  | .regular aw w (.bts (.mem m) (.regOrMem (.reg (.low r _))))
  | .regular aw w (.btr (.mem m) (.regOrMem (.reg (.low r _))))
  | .regular aw w (.btc (.mem m) (.regOrMem (.reg (.low r _)))) => some (aw, w, m, r)
  | _ => none

def placeBitOffset (i : Instr) (val : Val) (upper : BitVec 64) (s : MachineData) : R MachineData := do
  let some (aw, w, m, r) := bitOffsetMem? i | return s
  if (← rnd 8) == 0 then return s
  let some ea := eaOf aw val s upper m | return s
  let bytes := w.bytes
  -- Move the base register by `far` bytes (a multiple of the word size), when that leaves the
  -- index and the offset register alone.
  let far : Int ← match m.base with
    | some (.reg b) =>
      if b == r || m.idx.any (·.reg == b) || (← rndBool) then pure 0 else
        let range : Nat := min (2 ^ (w.bits - 5)) (2 ^ 40)
        let k : Int := (← rnd (2 * range) : Nat) - range
        pure (k / bytes * bytes)
    | _ => pure 0
  let s := match m.base with
    | some (.reg b) => { s with regs := s.regs.set64 b (s.regs.get64 b - BitVec.ofInt 64 far) }
    | _ => s
  let ea := ea - BitVec.ofInt 64 far
  -- The word: `far` back, then anywhere in the data memory, as a multiple of the word size.
  let off : Int := ((memBase.toNat : Int) + bytes + (← rnd (memSize - 2 * bytes) : Nat)) - ea.toNat
  let off := if aw == .W32 then off % 2 ^ 32 - (if off % 2 ^ 32 ≥ 2 ^ 31 then 2 ^ 32 else 0) else off
  let k : Int := Int.fdiv off bytes
  let bit : Int := k * w.bits + (← rnd w.bits : Nat)
  if bit < -(2 ^ (w.bits - 1) : Int) || bit ≥ 2 ^ (w.bits - 1) then return s
  let hi ← rnd64
  let v : BitVec 64 := (hi >>> w.bits <<< w.bits) ||| (BitVec.ofInt 64 bit &&& (BitVec.allOnes 64 >>> (64 - w.bits)))
  if r == .rsp && m.base == some (.reg .rsp) then return s
  return if m.base == some (.reg r) || m.idx.any (·.reg == r) then s else { s with regs := s.regs.set64 r v }

/-- `v` in the low `n` bits of register `r`, the rest unchanged. -/
def setLow (s : MachineData) (r : Reg64) (n : Nat) (v : Nat) : MachineData :=
  let old := s.regs.get64 r
  { s with regs := s.regs.set64 r ((old >>> n <<< n) ||| (BitVec.ofNat 64 v &&& (BitVec.allOnes 64 >>> (64 - n)))) }

/-- For `div` and `idiv`, most of the time: a dividend for which the quotient is at the edge of
the operand size (just inside or just outside), or anywhere inside, with a random remainder.
With random registers nearly every run would raise #DE. The divisor is read from the state (its
register or the memory `placeMemory` aimed at); when it is zero, or when the divisor or the
operand's address uses `rax` or `rdx`, which hold the dividend, the state is left alone. -/
def placeDivide (i : Instr) (val : Val) (upper : BitVec 64) (s : MachineData) : R MachineData := do
  let ⟨aw, w, src, signed⟩ ← match i with
    | .regular aw w (.div src) => pure (⟨aw, w, src, false⟩ : (_ : Width) × (w : Width) × RegOrMem w × Bool)
    | .regular aw w (.idiv src) => pure ⟨aw, w, src, true⟩
    | _ => return s
  if (← rnd 8) == 0 then return s
  let n := w.bits
  let uses (r : Reg64) : Bool := r == Reg64.rax || r == Reg64.rdx
  let raw : Option Nat := match w, src with
    | _, .reg (.low r _) => if uses r then none else some ((s.regs.get64 r).toNat % 2 ^ n)
    | _, .reg .bh => some ((s.regs.get64 .rbx).toNat / 256 % 256)
    | _, .reg .ch => some ((s.regs.get64 .rcx).toNat / 256 % 256)
    | _, .reg _ => none
    | _, .mem m =>
      if m.base.any (fun b => match b with | .reg r => uses r | _ => false) || m.idx.any (uses ·.reg)
      then none else do
        let a ← eaOf aw val s upper m
        let bs ← s.dmem.loadBytes a (n / 8)
        some (bs.foldr (fun b acc => acc * 256 + b.toNat) 0)
  let some d := raw | return s
  if d == 0 then return s
  let dividend : Int ← if signed then do
      let d : Int := if d ≥ 2 ^ (n - 1) then (d : Int) - 2 ^ n else d
      let lim : Int := 2 ^ (n - 1)
      let q : Int ← match ← rnd 6 with
        | 0 => pure (-lim) | 1 => pure (lim - 1) | 2 => pure lim | 3 => pure (-lim - 1)
        | _ => pure ((← rnd (2 ^ n) : Nat) - lim)
      let r : Int := (← rnd d.natAbs : Nat)
      let p := q * d
      pure (if p < 0 || (p == 0 && (← rndBool)) then p - r else p + r)
    else do
      let q : Nat ← match ← rnd 5 with
        | 0 => pure 0 | 1 => pure (2 ^ n - 1) | 2 => pure (2 ^ n)
        | _ => rnd (2 ^ n)
      pure ((q * d + (← rnd d) : Nat) : Int)
  let v : Nat := (dividend % 2 ^ (2 * n)).toNat
  if w == Width.W8 then return setLow s .rax 16 v
  return setLow (setLow s .rax n (v % 2 ^ n)) .rdx n (v / 2 ^ n)

/-- For a packed shift by an xmm register or memory, most of the time: a count below, at or above
the lane width, any byte, or any 64-bit value, and upper 64 bits (which the shifts ignore) zero or
random. A memory count is written where `placeMemory` aimed it, if that is in the data memory. -/
def placeShiftCount (i : Instr) (val : Val) (upper : BitVec 64) (s : MachineData) : R MachineData := do
  let some (aw, n, c) := (match i with
    | .avx aw _ (.psll n _ (.regOrMem c)) | .avx aw _ (.psrl n _ (.regOrMem c))
    | .avx aw _ (.vpsll n _ _ (.regOrMem c)) | .avx aw _ (.vpsrl n _ _ (.regOrMem c)) => some (aw, n, c)
    | _ => none : Option (Width × Width × AvxRegOrMem .W128)) | return s
  if (← rnd 8) == 0 then return s
  let lo : BitVec 64 ← match ← rnd 4 with
    | 0 => pure (BitVec.ofNat 64 (n.bits - 2 + (← rnd 5)))
    | 1 => pure (BitVec.ofNat 64 (← rnd n.bits))
    | 2 => pure (BitVec.ofNat 64 (← rnd 256))
    | _ => rnd64
  let hi : BitVec 64 ← if (← rndBool) then pure 0 else rnd64
  match c with
  | .avx (.xmm r) =>
    let old := s.zmms.get512 r
    return { s with zmms := s.zmms.set512 r ((old >>> 128 <<< 128) ||| ((hi ++ lo : BitVec 128).zeroExtend 512)) }
  | .mem m =>
    match eaOf aw val s upper m with
    | some a => return store8 (store8 s a lo) (a + 8) hi
    | none => return s

/-- For `pcmpeq` and `vpcmpeq`, which compare lanes for equality: random data almost never has
equal lanes, so three times in four the compared operand is made equal to the other operand on a
random half of its lanes (a register, or a memory operand where `placeMemory` aimed it, if that is
in the data memory). -/
def placeCompare (i : Instr) (val : Val) (upper : BitVec 64) (s : MachineData) : R MachineData := do
  let side {w : AvxWidth} : AvxRegOrMem w → RegMm ⊕ AddrExpr
    | .avx r => .inl r.base
    | .mem m => .inr m
  let some (aw, bytes, n, a, b) := (match i with
    | .avx aw w (.pcmpeq n (.avx d) src) => some (aw, w.bytes, n, d.base, side src)
    | .avx aw w (.vpcmpeq n _ (.avx a) src) => some (aw, w.bytes, n, a.base, side src)
    | _ => none : Option (Width × Nat × Width × RegMm × (RegMm ⊕ AddrExpr))) | return s
  if (← rnd 4) == 0 then return s
  let mut mask : BitVec 512 := 0
  for j in [0:512 / n.bits] do
    if ← rndBool then mask := mask ||| (((BitVec.allOnes 512) >>> (512 - n.bits)) <<< (j * n.bits))
  let av := s.zmms.get512 a
  match b with
  | .inl r =>
    let old := s.zmms.get512 r
    return { s with zmms := s.zmms.set512 r ((av &&& mask) ||| (old &&& ~~~mask)) }
  | .inr m =>
    match eaOf aw val s upper m with
    | some ea =>
      let mut t := s
      for j in [0:bytes / 8] do
        let q := (List.range 8).foldl (fun (q : BitVec 64) k =>
          q ||| ((BitVec.ofNat 64 ((t.dmem.get? (ea + BitVec.ofNat 64 (8 * j + k))).getD 0).toNat) <<< (8 * k))) 0
        let sh := 64 * j
        let mq := (mask >>> sh).setWidth 64
        t := store8 t (ea + BitVec.ofNat 64 (8 * j)) (((av >>> sh).setWidth 64 &&& mq) ||| (q &&& ~~~mq))
      return t
    | none => return s

/-- For the BMI1 and BMI2 bit operations, most of the time: for `bextr`, a control (bits 0 to 15 of
its register, the rest random) whose start and length are zero, inside the operand, straddling its
top or beyond it, or whose length is above the width; for `bzhi`, an index (bits 0 to 7) below, at or
above the width, with random bits above bit 7 half of the time; for `blsi`, `blsmsk` and `blsr`, a
zero source; for `pdep` and `pext`, a sparse or dense mask. A register in the memory operand's address
is left alone, and so is memory outside the data memory. -/
def placeBmi (i : Instr) (val : Val) (upper : BitVec 64) (s : MachineData) : R MachineData := do
  let .regular aw w op := i | return s
  let some (kind, o) := (match op with
    | .bextr _ _ c => some (0, RegOrMem.reg c)
    | .bzhi _ _ c => some (1, .reg c)
    | .blsi _ src | .blsmsk _ src | .blsr _ src => some (2, src)
    | .pdep _ _ src | .pext _ _ src => some (3, src)
    | _ => none : Option (Nat × RegOrMem w)) | return s
  if (← rnd 8) == 0 then return s
  let n := w.bits
  let m? := AddrExpr.ofInstr i
  let inAddr (r : Reg64) : Bool := m?.any fun m => m.base == some (.reg r) || m.idx.any (·.reg == r)
  let junk ← rnd64
  -- `v` in the low `n` bits of operand `o`; in memory, random bits above them.
  let put (s : MachineData) (v : Nat) : MachineData := match o with
    | .reg (.low r _) => if inAddr r then s else setLow s r n v
    | .reg _ => s
    | .mem m => match eaOf aw val s upper m with
      | some a => store8 s a ((junk >>> n <<< n) ||| BitVec.ofNat 64 (v % 2 ^ n))
      | none => s
  match kind with
  | 0 =>
    let start : Nat ← match ← rnd 5 with
      | 0 => pure 0
      | 1 => rnd n
      | 2 => pure (n - 1 - (← rnd 4))
      | 3 => pure (n + (← rnd 4))
      | _ => rnd 256
    let len : Nat ← match ← rnd 5 with
      | 0 => pure 0
      | 1 => rnd (n - start % n + 1)
      | 2 => pure (n - start % n + 1 + (← rnd 8))
      | 3 => pure (n + (← rnd 8))
      | _ => rnd 256
    let hi : Nat ← if (← rndBool) then pure 0 else rnd (2 ^ 16)
    return put s (hi * 2 ^ 16 + len % 256 * 256 + start % 256)
  | 1 =>
    let idx : Nat ← match ← rnd 4 with
      | 0 => rnd n
      | 1 => pure (n - 2 + (← rnd 4))
      | 2 => pure (n + (← rnd (256 - n)))
      | _ => rnd 256
    let hi : Nat ← if (← rndBool) then pure 0 else rnd (2 ^ 24)
    return put s (hi * 256 + idx)
  | 2 => return if (← rndBool) then put s 0 else s
  | _ =>
    let bits : Nat ← rnd n
    let mut v : Nat := 0
    let dense ← rndBool
    for j in [0:n] do
      let p ← rnd n
      if (if dense then p ≥ bits / 4 else p < bits / 8 + 1) then v := v ||| (1 <<< j)
    return put s v

/-- For `cbw` and `cwd`, most of the time: the bit they copy (bit `w/2 - 1` of RAX for `cbw`, bit
`w - 1` for `cwd`) set or clear, with the bits around it, and RDX for `cwd`, random or the opposite of
the result (all ones or all zeros). -/
def placeConvert (i : Instr) (s : MachineData) : R MachineData := do
  let .regular _ w op := i | return s
  let some n := (match op with | .cbw => some (w.bits / 2) | .cwd => some w.bits | _ => none) | return s
  if n == 0 || (← rnd 8) == 0 then return s
  let neg ← rndBool
  let rax := s.regs.get64 .rax
  let bit := BitVec.ofNat 64 (2 ^ (n - 1))
  let low : BitVec 64 ← match ← rnd 3 with
    | 0 => pure (if neg then bit else 0)
    | 1 => pure (if neg then BitVec.allOnes 64 else bit - 1)
    | _ => pure ((rax &&& ~~~bit) ||| (if neg then bit else 0))
  let mask := BitVec.allOnes 64 >>> (64 - n)
  let s := { s with regs := s.regs.set64 .rax ((rax &&& ~~~mask) ||| (low &&& mask)) }
  if op matches .cwd && (← rndBool) then
    return { s with regs := s.regs.set64 .rdx (if neg then 0 else BitVec.allOnes 64) }
  return s

/-- A random starting state for `i` placed at `pc` with `len` bytes. -/
def rndStateFor (i : Instr) (val : Val) (pc : BitVec 64) (len : Nat) : R MachineData := do
  let s ← placeLoop i (← placeJrcxz i (← placeString i (← placeStack i (← rndState))))
  let s ← placeMemory i val s
  let s ← placeShiftCount i val (pc + BitVec.ofNat 64 len) s
  let s ← placeBitOffset i val (pc + BitVec.ofNat 64 len) s
  let s ← placeDivide i val (pc + BitVec.ofNat 64 len) s
  let s ← placeCompare i val (pc + BitVec.ofNat 64 len) s
  let s ← placeBmi i val (pc + BitVec.ofNat 64 len) s
  let s ← placeConvert i s
  placeTarget i val (pc + BitVec.ofNat 64 len) s

/-- Where Kraken's run (with unspecified values zero) leaves the program counter, if it completes. -/
def krakenPc (i : Instr) (s : MachineData) (pc : BitVec 64) (len : Nat) (labels : LabelMap) : Option (BitVec 64) :=
  match runEffects 0 (@Kraken.run (labelsOf labels) i s (span pc len)) with
  | .ok st => some st.pc.toBitVec
  | .error _ => none

/-- Whether the address is canonical with 4-level paging, as in the test's spec state. -/
def canonical48 (a : BitVec 64) : Bool := (a.setWidth 48).signExtend 64 == a

/-! ## Driver -/

structure Stats where
  tried : Nat := 0
  unencodable : Nat := 0
  agree : Nat := 0
  bothFault : Nat := 0
  krakenOnlyFault : Nat := 0
  imprecise : Nat := 0
  unsound : Nat := 0
  specFail : Nat := 0
  byForm : Std.HashMap String (Nat × Nat) := {}
  /-- Per form, runs in which both sides fault. -/
  faultsByForm : Std.HashMap String Nat := {}
  notes : Array String := #[]
  impreciseNames : Std.HashMap String Nat := {}
  /-- Imprecision and Kraken-only faults on instructions not listed in `imprecise`. -/
  incomplete : Nat := 0
  /-- Per form, for instructions listed in `imprecise`: runs, and runs that showed imprecision. -/
  listed : Std.HashMap String (Nat × Nat) := {}
  /-- Placed instructions covered by `proved_matches` (`Instr.proved`). -/
  proved : Nat := 0
  /-- Placed instructions whose constructor is `.proved` or `.partial` in `opCoverage`/`avxCoverage` but which
  are not in `Instr.proved`: the table claims more than the theorems cover. -/
  overclaimed : Nat := 0
  /-- Soundness failures that are GAP-1: Kraken branches to a non-canonical address, where the
  spec raises #GP. Expected, and not counted as `unsound`. -/
  gap1 : Nat := 0
  /-- Zero-count `rep movs`/`rep stos` at a 32-bit address size: known unsound (GAP-14). The spec,
  as amended by the errata override, allows three outcomes and Kraken only two of them; the test
  compares register by register, where both sides leave `RCX`, `RSI` and `RDI` undetermined, so it
  cannot see the missing joint outcome. Counted here instead of in `agree`. -/
  gap14 : Nat := 0
  /-- Not mapped to the spec (`.unmapped`, `.noSpec`, `.directive`), from a source that draws
  every constructor (`Source.allCtors`). -/
  unmapped : Nat := 0

def hexBytes (bs : List UInt8) : String :=
  " ".intercalate (bs.map fun b => let s := String.ofList (Nat.toDigits 16 b.toNat); if s.length < 2 then "0" ++ s else s)

/-- Place an instruction: choose its address and a length at which the chosen constant values give
an encoding of that length (they can depend on it), aim its `rip`-relative operands, and solve for
the label addresses. Then check that Kraken's own evaluation of every constant (`ConstExpr.interp!`)
under those labels gives the chosen values, and encode again exactly as the theorems do, with that
evaluation, checking that this gives the same bytes. -/
def place (i : Instr) (sl : Slots) (choice : Nat) :
    R (Except String (Option (Enc × BitVec 64 × LabelMap × Val))) := do
  let pc := codeBase + BitVec.ofNat 64 (← rnd 4096)
  -- A label without a slot has no address: skip the instruction, as there is nothing to place.
  -- (The labels the slots define do not depend on the address.)
  if !sl.resolves i (span pc 0) then return .ok none
  let fits (sl : Slots) (n : Nat) := (encode i choice (sl.val (span pc n))).any (·.bytes.length == n)
  let some n := (List.range 16).find? (fits sl) | return .ok none
  -- A `rip`-relative displacement is always 32 bits, so aiming it does not change the length.
  let sl ← sl.aim (pc + BitVec.ofNat 64 n)
  if !fits sl n then return .error "aimed encoding vanished"
  let p := span pc n
  let labels := sl.labels p
  if let some why := sl.check labels p then return .error why
  let val : Val := fun c => @ConstExpr.interp! (labelsOf labels) c p
  let some e := encode i choice val | return .error "labels give no encoding"
  let some e₁ := encode i choice (sl.val p) | return .error "unreachable"
  if e.bytes != e₁.bytes then
    return .error s!"labels give different bytes: {hexBytes e.bytes} vs {hexBytes e₁.bytes}"
  return .ok (some (e, pc, labels, sl.val p))

/-- An instruction of a mapped constructor in a shape the scope ledger lists as not connected to the
spec yet (`Operation.unmapped`, `AvxOperation.unmapped`, `Scope.lean`): a lane width or the like
without encoder rows, where the constructor's other shapes have them (`.partial`). Read from the
ledger, so that a shape added there is left out here too. -/
def _root_.Kraken.X64.Instr.laneUnmapped : Instr → Bool
  | .regular _ _ op => op.unmapped
  | .avx _ _ op => op.unmapped

/-- Not mapped to the spec: its constructor (`.unmapped`, `.noSpec`, `.directive`), or its lane width
(`Instr.laneUnmapped`). -/
def _root_.Kraken.X64.Instr.notMapped (i : Instr) : Bool :=
  i.coverage == .unmapped || i.coverage == .noSpec || i.coverage == .directive || i.laneUnmapped

def oneTest (st : Stats) (maxNotes : Nat) (src : Source := ownSource) (k : Nat := 0) : R Stats := do
  let (i, sl) ← src.gen k
  let choice ← rnd 6
  let unmapped := i.notMapped
  if unmapped && src.allCtors then return { st with unmapped := st.unmapped + 1 }
  let mut st := { st with tried := st.tried + 1 }
  if unmapped then
    return { st with specFail := st.specFail + 1,
                     notes := st.notes.push s!"HARNESS {Kraken.X64.ATT.instr i}: generated, but not in scope in `opCoverage`" }
  let (e, pc, labels, val) ← match ← place i sl choice with
    | .ok (some r) => pure r
    | .ok none => return { st with unencodable := st.unencodable + 1 }
    | .error why =>
      return { st with specFail := st.specFail + 1, notes := st.notes.push s!"HARNESS {Kraken.X64.ATT.instr i}: {why}" }
  st := { st with proved := st.proved + i.proved.toNat }
  if i.coverage.claimsProof && !i.proved then
    st := { st with overclaimed := st.overclaimed + 1,
                    notes := st.notes.push s!"OVERCLAIMED {Kraken.X64.ATT.instr i}: its constructor is `{repr i.coverage}`, but it is not in `Instr.proved`" }
  let s ← rndStateFor i val pc e.bytes.length
  let k0 := runKraken i s pc e.bytes.length labels 0
  let k1 := runKraken i s pc e.bytes.length labels UInt64.size.pred.toUInt64
  let s0 := runSpec e s pc false
  let s1 := runSpec e s pc true
  let v := compare k0 k1 s0 s1
  let isGap1 := match v, s0, krakenPc i s pc e.bytes.length labels with
    | .unsound _, .fault "exception 13", some t => !canonical48 t
    | _, _, _ => false
  if isGap1 then return { st with gap1 := st.gap1 + 1 }
  let isGap14 := match i with
    | .regular .W32 _ (.movs true) | .regular .W32 _ (.stos true) =>
      (s.regs.get64 .rcx).setWidth 32 == 0
    | _ => false
  if isGap14 then return { st with gap14 := st.gap14 + 1 }
  let formName := (repr e.form).pretty
  let (n, bad) := st.byForm.getD formName (0, 0)
  let listed := imprecise i
  let isLoose := match v with | .imprecise _ | .krakenOnlyFault _ => true | _ => false
  let isBad := match v with
    | .unsound _ | .specFail _ => true
    | _ => isLoose && !listed
  st := { st with byForm := st.byForm.insert formName (n + 1, bad + isBad.toNat) }
  if listed then
    let (ln, li) := st.listed.getD formName (0, 0)
    st := { st with listed := st.listed.insert formName (ln + 1, li + isLoose.toNat) }
  let note (kind why : String) : String :=
    s!"{kind} {formName} [{hexBytes e.bytes}] {Kraken.X64.ATT.instr i}: {why}"
  let push (s : Stats) (kind why : String) : Stats :=
    { s with notes := if s.notes.size < maxNotes then s.notes.push (note kind why) else s.notes }
  match v with
  | .agree => return { st with agree := st.agree + 1 }
  | .bothFault =>
    let fb := st.faultsByForm.insert formName (st.faultsByForm.getD formName 0 + 1)
    return { st with bothFault := st.bothFault + 1, faultsByForm := fb }
  | .krakenOnlyFault why =>
    st := { st with krakenOnlyFault := st.krakenOnlyFault + 1 }
    return if listed then st else push { st with incomplete := st.incomplete + 1 } "INCOMPLETE" why
  | .imprecise ns =>
    let m := ns.foldl (fun m n => m.insert n (m.getD n 0 + 1)) st.impreciseNames
    st := { st with imprecise := st.imprecise + 1, impreciseNames := m }
    return if listed then st
      else push { st with incomplete := st.incomplete + 1 } "INCOMPLETE" s!"Kraken leaves {ns} undetermined"
  | .unsound why => return push { st with unsound := st.unsound + 1 } "UNSOUND" why
  | .specFail why => return push { st with specFail := st.specFail + 1 } "SPEC-FAIL" why

def runTests (seed n : Nat) (maxNotes : Nat := 40) (src : Source := ownSource) : Stats := Id.run do
  let mut st : Stats := {}
  let mut g := mkStdGen seed
  for k in [0:n] do
    let (st', g') := (oneTest st maxNotes src k).run g
    st := st'
    g := g'
  return st

/-- How many of Kraken's constructors each `Coverage` status has (`opCoverage`, `avxCoverage`). -/
def coverageSummary : String :=
  let all := opCoverage ++ avxCoverage
  let count (c : Coverage) := (all.filter (·.2 == c)).length
  s!"Kraken's {all.length} x64 constructors: proved {count .proved}, partial {count .partial}, " ++
  s!"tested {count .tested}, " ++
  s!"unmapped {count .unmapped}, no spec {count .noSpec}, directive {count .directive}\n"

def Stats.report (st : Stats) : String :=
  let forms := st.byForm.toList.toArray.qsort (fun a b => a.1 < b.1)
  let lines := forms.toList.map fun (f, (n, b)) =>
    s!"  {f}: {n} runs, {b} bad, {st.faultsByForm.getD f 0} both fault"
  let imp := st.impreciseNames.toList.toArray.qsort (fun a b => a.1 < b.1)
  let stale := (st.listed.toList.filter fun (_, (n, i)) => n > 0 && i == 0).map (·.1)
  s!"tried {st.tried}: unencodable {st.unencodable}, agree {st.agree}, both fault {st.bothFault}, " ++
  s!"Kraken-only fault {st.krakenOnlyFault}, imprecise {st.imprecise}, UNSOUND {st.unsound}, " ++
  s!"SPEC-FAIL {st.specFail}, INCOMPLETE (not listed in `imprecise`) {st.incomplete}, " ++
  s!"GAP-1 (non-canonical branch target) {st.gap1}, " ++
  s!"GAP-14 (zero-count addr32 rep, known unsound) {st.gap14}\n" ++
  (if st.unmapped == 0 then "" else s!"not mapped to the spec, not run {st.unmapped}\n") ++
  s!"of the {st.tried - st.unencodable} placed, {st.proved} are covered by `proved_matches`; " ++
  s!"OVERCLAIMED (constructor `.proved` or `.partial`, instruction not) {st.overclaimed}\n" ++
  coverageSummary ++
  s!"forms exercised: {forms.size}\n" ++ "\n".intercalate lines ++ "\n" ++
  s!"imprecise components: {imp.toList}\n" ++
  String.join (stale.map fun f => s!"listed in `imprecise` but precise in this run: {f}\n") ++
  "\n".intercalate st.notes.toList

/-- Whether the run found a soundness, spec or completeness failure, or a placed instruction that
the coverage table calls proved but `Instr.proved` does not cover. -/
def Stats.failed (st : Stats) : Bool := st.unsound + st.specFail + st.incomplete + st.overclaimed != 0

/-- `i` with each constant replaced by a symbol `C{n}`, `n` the first slot with that constant.
Branch targets are labels already, and stay. -/
def withSymbols (sl : Slots) (i : Instr) : Instr :=
  let f (c : ConstExpr) : ConstExpr := match sl.findIdx? (·.expr == c) with
    | some n => .label s!"C{n}"
    | none => c
  let addr (a : AddrExpr) : AddrExpr := { a with disp := f a.disp }
  let rm {w} : RegOrMem w → RegOrMem w | .mem a => .mem (addr a) | r => r
  let cnt : ShiftCountExpr → ShiftCountExpr | .imm8 c => .imm8 (f c) | c => c
  let avxRm {w} : AvxRegOrMem w → AvxRegOrMem w | .mem a => .mem (addr a) | r => r
  let scnt : AvxShiftCount → AvxShiftCount | .imm8 c => .imm8 (f c) | .regOrMem r => .regOrMem (avxRm r)
  match i with
  | .regular aw w (.mul s) => .regular aw w (.mul (rm s))
  | .regular aw w (.imul1 s) => .regular aw w (.imul1 (rm s))
  | .regular aw w (.div s) => .regular aw w (.div (rm s))
  | .regular aw w (.idiv s) => .regular aw w (.idiv (rm s))
  | .regular aw w (.adcx d s) => .regular aw w (.adcx d (rm s))
  | .regular aw w (.adox d s) => .regular aw w (.adox d (rm s))
  | .regular aw w (.mulx h l s) => .regular aw w (.mulx h l (rm s))
  | .regular aw w (.rorx d s c) => .regular aw w (.rorx d (rm s) (f c))
  | .regular aw w (.shlx d s c) => .regular aw w (.shlx d (rm s) c)
  | .regular aw w (.shrx d s c) => .regular aw w (.shrx d (rm s) c)
  | .regular aw w (.sarx d s c) => .regular aw w (.sarx d (rm s) c)
  | .regular aw w (.andn d v s) => .regular aw w (.andn d v (rm s))
  | .regular aw w (.bextr d s v) => .regular aw w (.bextr d (rm s) v)
  | .regular aw w (.blsi d s) => .regular aw w (.blsi d (rm s))
  | .regular aw w (.blsmsk d s) => .regular aw w (.blsmsk d (rm s))
  | .regular aw w (.blsr d s) => .regular aw w (.blsr d (rm s))
  | .regular aw w (.bzhi d s v) => .regular aw w (.bzhi d (rm s) v)
  | .regular aw w (.pdep d v s) => .regular aw w (.pdep d v (rm s))
  | .regular aw w (.pext d v s) => .regular aw w (.pext d v (rm s))
  | .regular aw w (.imul d a b) =>
    .regular aw w (.imul d (rm a) (match b with | .imm c => .imm (f c) | .regOrMem r => .regOrMem (rm r)))
  | .regular aw w (.inc s) => .regular aw w (.inc (rm s))
  | .regular aw w (.dec s) => .regular aw w (.dec (rm s))
  | .regular aw w (.neg s) => .regular aw w (.neg (rm s))
  | .regular aw w (.not s) => .regular aw w (.not (rm s))
  | .regular aw w (.test a b) =>
    .regular aw w (.test (rm a) (match b with | .imm c => .imm (f c) | .regOrMem r => .regOrMem (rm r)))
  | .regular aw w (.shld d s c) =>
    .regular aw w (.shld (rm d) s (match c with | .imm8 c => .imm8 (f c) | c => c))
  | .regular aw w (.shrd d s c) => .regular aw w (.shrd (rm d) s (cnt c))
  | .regular aw w (.shl d c) => .regular aw w (.shl (rm d) (cnt c))
  | .regular aw w (.shr d c) => .regular aw w (.shr (rm d) (cnt c))
  | .regular aw w (.sar d c) => .regular aw w (.sar (rm d) (cnt c))
  | .regular aw w (.rol d c) => .regular aw w (.rol (rm d) (cnt c))
  | .regular aw w (.ror d c) => .regular aw w (.ror (rm d) (cnt c))
  | .regular aw w (.rcl d c) => .regular aw w (.rcl (rm d) (cnt c))
  | .regular aw w (.rcr d c) => .regular aw w (.rcr (rm d) (cnt c))
  | .avx aw w (.padd n d (.mem a)) => .avx aw w (.padd n d (.mem (addr a)))
  | .avx aw w (.pand d (.mem a)) => .avx aw w (.pand d (.mem (addr a)))
  | .avx aw w (.pandn d (.mem a)) => .avx aw w (.pandn d (.mem (addr a)))
  | .avx aw w (.por d (.mem a)) => .avx aw w (.por d (.mem (addr a)))
  | .avx aw w (.pxor d (.mem a)) => .avx aw w (.pxor d (.mem (addr a)))
  | .avx aw w (.vpand d a b) => .avx aw w (.vpand d a (avxRm b))
  | .avx aw w (.vpandn d a b) => .avx aw w (.vpandn d a (avxRm b))
  | .avx aw w (.vpor d a b) => .avx aw w (.vpor d a (avxRm b))
  | .avx aw w (.vpxor d a b) => .avx aw w (.vpxor d a (avxRm b))
  | .avx aw w (.movdqa d s) => .avx aw w (.movdqa (avxRm d) (avxRm s))
  | .avx aw w (.movups d s) => .avx aw w (.movups (avxRm d) (avxRm s))
  | .avx aw w (.movaps d s) => .avx aw w (.movaps (avxRm d) (avxRm s))
  | .avx aw w (.movdqu d s) => .avx aw w (.movdqu (avxRm d) (avxRm s))
  | .avx aw w (.vmovdqu d s) => .avx aw w (.vmovdqu (avxRm d) (avxRm s))
  | .avx aw w (.vmovups d s) => .avx aw w (.vmovups (avxRm d) (avxRm s))
  | .avx aw w (.vmovaps d s) => .avx aw w (.vmovaps (avxRm d) (avxRm s))
  | .avx aw w (.vmovdqa d s) => .avx aw w (.vmovdqa (avxRm d) (avxRm s))
  | .avx aw w (.vmovIn n d s) => .avx aw w (.vmovIn n d (rm s))
  | .avx aw w (.vmovOut n d s) => .avx aw w (.vmovOut n (rm d) s)
  | .avx aw w (.movToAvx n d s) => .avx aw w (.movToAvx n d (rm s))
  | .avx aw w (.movFromAvx n d s) => .avx aw w (.movFromAvx n (rm d) s)
  | .avx aw w (.pcmpeq n d (.mem a)) => .avx aw w (.pcmpeq n d (.mem (addr a)))
  | .avx aw w (.vpcmpeq n d a b) => .avx aw w (.vpcmpeq n d a (avxRm b))
  | .avx aw w (.vpadd n d a b) => .avx aw w (.vpadd n d a (avxRm b))
  | .avx aw w (.vpsrl n d s c) => .avx aw w (.vpsrl n d (avxRm s) (scnt c))
  | .avx aw w (.vpsll n d s c) => .avx aw w (.vpsll n d (avxRm s) (scnt c))
  | .avx aw w (.psll n d c) => .avx aw w (.psll n d (scnt c))
  | .avx aw w (.psrl n d c) => .avx aw w (.psrl n d (scnt c))
  | .avx aw w (.vmovdqu32 d s) => .avx aw w (.vmovdqu32 (avxRm d) (avxRm s))
  | .avx aw w (.vmovdqa32 d s) => .avx aw w (.vmovdqa32 (avxRm d) (avxRm s))
  | .avx aw w (.vpternlog n d a b c) => .avx aw w (.vpternlog n d a (avxRm b) (f c))
  | .avx aw w (.vpror n d s c) => .avx aw w (.vpror n d (avxRm s) (f c))
  | .avx aw w (.vpshufb d a b) => .avx aw w (.vpshufb d a (avxRm b))
  | .avx aw w (.vshufps d a b c) => .avx aw w (.vshufps d a (avxRm b) (f c))
  | .avx aw w (.vpclmulqdq d a b c) => .avx aw w (.vpclmulqdq d a (avxRm b) (f c))
  | .avx aw w (.vpermi2 n d a b) => .avx aw w (.vpermi2 n d a (avxRm b))
  | .avx aw w (.vperm n d a b) => .avx aw w (.vperm n d a (avxRm b))
  | .avx aw w (.vpunpckl n d a b) => .avx aw w (.vpunpckl n d a (avxRm b))
  | .avx aw w (.vpunpckh n d a b) => .avx aw w (.vpunpckh n d a (avxRm b))
  | .avx aw w (.vperm2i128 d a b c) => .avx aw w (.vperm2i128 d a (avxRm b) (f c))
  | .avx aw w (.punpckl n d s) => .avx aw w (.punpckl n d (avxRm s))
  | .avx aw w (.punpckh n d s) => .avx aw w (.punpckh n d (avxRm s))
  | .avx aw w (.vinserti64x4 d a b c) => .avx aw w (.vinserti64x4 d a (avxRm b) (f c))
  | .avx aw w (.palignr d s c) => .avx aw w (.palignr d (avxRm s) (f c))
  | .avx aw w (.pblendw d s c) => .avx aw w (.pblendw d (avxRm s) (f c))
  | .avx aw w (.pclmulqdq d s c) => .avx aw w (.pclmulqdq d (avxRm s) (f c))
  | .avx aw w (.addps d (.mem a)) => .avx aw w (.addps d (.mem (addr a)))
  | .avx aw w (.subps d (.mem a)) => .avx aw w (.subps d (.mem (addr a)))
  | .avx aw w (.pshufd d s c) => .avx aw w (.pshufd d (avxRm s) (f c))
  | .avx aw w (.pshufb d (.mem a)) => .avx aw w (.pshufb d (.mem (addr a)))
  | .avx aw w (.sha256msg1 d (.mem a)) => .avx aw w (.sha256msg1 d (.mem (addr a)))
  | .avx aw w (.sha256msg2 d (.mem a)) => .avx aw w (.sha256msg2 d (.mem (addr a)))
  | .avx aw w (.sha256rnds2 d (.mem a)) => .avx aw w (.sha256rnds2 d (.mem (addr a)))
  | .regular aw w (.mov d s) =>
    .regular aw w (.mov (rm d) (match s with | .imm c => .imm (f c) | .regOrMem r => .regOrMem (rm r)))
  | .regular aw w (.movbe d s) => .regular aw w (.movbe (rm d) (rm s))
  | .regular aw w (.movsx d s) => .regular aw w (.movsx d (rm s))
  | .regular aw w (.movzx d s) => .regular aw w (.movzx d (rm s))
  | .regular aw w (.lea d a) => .regular aw w (.lea d (addr a))
  | .regular aw w (.cmovcc cc d s) => .regular aw w (.cmovcc cc d (rm s))
  | .regular aw w (.tzcnt d s) => .regular aw w (.tzcnt d (rm s))
  | .regular aw w (.lzcnt d s) => .regular aw w (.lzcnt d (rm s))
  | .regular aw w (.popcnt d s) => .regular aw w (.popcnt d (rm s))
  | .regular aw w (.bsf d s) => .regular aw w (.bsf d (rm s))
  | .regular aw w (.bsr d s) => .regular aw w (.bsr d (rm s))
  | .regular aw w (.bt d s) =>
    .regular aw w (.bt (rm d) (match s with | .imm c => .imm (f c) | .regOrMem r => .regOrMem (rm r)))
  | .regular aw w (.bts d s) =>
    .regular aw w (.bts (rm d) (match s with | .imm c => .imm (f c) | .regOrMem r => .regOrMem (rm r)))
  | .regular aw w (.btr d s) =>
    .regular aw w (.btr (rm d) (match s with | .imm c => .imm (f c) | .regOrMem r => .regOrMem (rm r)))
  | .regular aw w (.btc d s) =>
    .regular aw w (.btc (rm d) (match s with | .imm c => .imm (f c) | .regOrMem r => .regOrMem (rm r)))
  | .regular aw w (.xchg d s) => .regular aw w (.xchg (rm d) s)
  | .regular aw w (.setcc cc d) => .regular aw w (.setcc cc (rm d))
  | .regular aw w (.push s) =>
    .regular aw w (.push (match s with | .imm c => .imm (f c) | .regOrMem r => .regOrMem (rm r)))
  | .regular aw w (.pop d) => .regular aw w (.pop (rm d))
  | .regular aw w (.jmp (.mem a)) => .regular aw w (.jmp (.mem (addr a)))
  | .regular aw w (.call (.mem a)) => .regular aw w (.call (.mem (addr a)))
  | .regular aw w op => match aluParts op with
    | some (mk, d, s) => .regular aw w (mk (rm d) (match s with | .imm c => .imm (f c) | .regOrMem r => .regOrMem (rm r)))
    | none => i
  | i => i

/-- A constant in the assembler's syntax, fully parenthesized, with the two ends of the instruction
as the labels `__b` and `__e` around it. Kraken's printers spell the end `.`, which the
assembler reads as the start (GAP-8), and print nested differences without parentheses. -/
def asExpr : ConstExpr → String
  | .label l => l
  | .int64 v => s!"({v})"
  | .after_current_instruction => "__e"
  | .add a b => s!"({asExpr a}+{asExpr b})"
  | .sub a b => s!"({asExpr a}-{asExpr b})"

/-- Random instructions with their encodings, for comparison with an assembler and linker
(`bugfinders/KrakenSDM/tool/check-encodings.py`). A constant's value can depend on the instruction's
length, so for each length among the encodings there is one line, of tab-separated fields:

- the instruction's index;
- its AT&T syntax, with each constant replaced by a symbol `C{n}` (`withSymbols`);
- the address;
- definitions (`name=expression`, `;`-separated) of the labels, relative to `__b`, the start of the
  instruction, so that they reach the bytes through relocations, and of each `C{n}` as its constant
  in the assembler's syntax (`asExpr`); a `rip`-relative displacement `d` as the address `__e+d`,
  which the assembler reads as the target;
- the same definitions as numbers: the labels' addresses and the constants' values;
- the bytes of every encoding of that length under those labels (`-` if there are none). -/
def encodingLines (seed n : Nat) (src : Source := ownSource) : List String := Id.run do
  let mut g := mkStdGen seed
  let mut out : Array String := #[]
  let mut unmapped := 0
  for k in [0:n] do
    let ((i, sl), g') := (src.gen k).run g
    g := g'
    if src.allCtors && i.notMapped then
      unmapped := unmapped + 1
      continue
    let text := s!"{k}\t{Kraken.X64.ATT.instr (withSymbols sl i)}\t{codeBase.toNat}"
    let line (p : Std.Rco Int64) (encs : String) : String :=
      let labels := sl.labels p
      let off (a : Int64) := (a - p.lower).toInt
      let consts := (sl.toList.zipIdx.filter (·.1.pos != .branch))
      let syms := labels.map (fun (l, a) => s!"{l}=__b+({off a})") ++
        consts.map fun (s, n) => s!"C{n}=" ++ if s.pos == .rip then s!"__e+{asExpr s.expr}" else asExpr s.expr
      let nums := labels.map (fun (l, a) => s!"{l}={a.toInt}") ++
        consts.map fun (s, n) => s!"C{n}={(s.valueAt p).toInt}"
      s!"{text}\t{";".intercalate syms}\t{";".intercalate nums}\t{encs}"
    let lens := if !sl.resolves i (span codeBase 0) then [] else (List.range 16).filter fun len =>
      (List.range 6).any fun c => (encode i c (sl.val (span codeBase len))).any (·.bytes.length == len)
    if lens.isEmpty then
      -- Labels for an instruction of no length: an out-of-range relative value stays out of range
      -- for any real length, since the generator puts it beyond the range by more than 15.
      out := out.push (line (span codeBase 0) "-")
    for len in lens do
      let p := span codeBase len
      let val : Val := fun c => @ConstExpr.interp! (labelsOf (sl.labels p)) c p
      -- Only encodings of this length: the theorems pair `val` at `p` with an encoding `Placed`
      -- at `p`, which fixes its length.
      let encs := (((encodings i val).filter (·.bytes.length == len)).map (hexBytes ·.bytes)).eraseDups
      out := out.push (line p ("|".intercalate encs))
  if unmapped != 0 then
    out := out.push s!"# unmapped {unmapped}"
  return out.toList

/-! ## Hardware comparison

`hwLines` gives, for random instructions, everything `bugfinders/KrakenSDM/tool/hw-diff.py` needs to
run them on a processor and compare: the bytes and address, the branch target if any, the initial
state, and the outcomes of Kraken and of the spec model (each run with both oracles, as in
`oneTest`). -/

def jsonStr (s : String) : String :=
  "\"" ++ (s.toList.map fun c => if c == '"' then "\\\"" else if c == '\\' then "\\\\" else c.toString).foldl (· ++ ·) "" ++ "\""

def Result.json : Result → String
  | .ok cs => "{\"comps\": [" ++ ", ".intercalate (cs.map fun (n, v) => s!"[{jsonStr n}, {jsonStr v}]") ++ "]}"
  | .fault m => "{\"fault\": " ++ jsonStr m ++ "}"
  | .specFail m => "{\"specFail\": " ++ jsonStr m ++ "}"

def hwLines (seed n : Nat) : List String := Id.run do
  let mut g := mkStdGen seed
  let mut out : Array String := #[]
  for k in [0:n] do
    let (line, g') := (go k).run g
    g := g'
    if let some l := line then out := out.push l
  return out.toList
where
  go (k : Nat) : R (Option String) := do
    let (i, sl) ← rndInstr
    let choice ← rnd 6
    let .ok (some (e, pc, labels, val)) ← place i sl choice | return none
    let len := e.bytes.length
    let s ← rndStateFor i val pc len
    let k0 := runKraken i s pc len labels 0
    let k1 := runKraken i s pc len labels UInt64.size.pred.toUInt64
    let s0 := runSpec e s pc false
    let s1 := runSpec e s pc true
    -- Where control goes if not to the next instruction, by the spec or else by Kraken: the
    -- harness maps code there.
    let next := pc + BitVec.ofNat 64 len
    let specPc := match runOutcome (fun _ => 0) (Sdm.run e (specState s pc e.bytes)) with
      | .ok (_, σ) => some σ.rip
      | .error _ => none
    let target := ((specPc.filter (· != next)) <|> ((krakenPc i s pc len labels).filter (· != next))).map
      fun a => toString a.toNat
    let f := s.status
    let flags := [f.cf, f.pf, f.af, f.zf, f.sf, f.of, s.df].map fun b => if b then "true" else "false"
    -- Both sides fault because an access leaves the data memory, and only for that reason.
    let memMsg (r : Result) := match r with
      | .fault m => m.startsWith "load outside" || m.startsWith "store outside" ||
        m.startsWith "unimplemented: AVX nonmem" || m.startsWith "exception 14"
      | _ => false
    let outside := memMsg k0 && memMsg s0
    let mem := (List.range memSize).map fun j => toString (((s.dmem.get? (memBase + BitVec.ofNat 64 j)).map (·.toNat)).getD 0)
    return some <|
      "{" ++ s!"\"i\": {k}, \"asm\": {jsonStr (Kraken.X64.ATT.instr i)}, \"form\": {jsonStr (repr e.form).pretty}, " ++
      s!"\"proved\": {if i.proved then "true" else "false"}, \"pc\": {pc.toNat}, " ++
      s!"\"bytes\": {jsonStr (hexBytes e.bytes)}, \"target\": {target.getD "null"}, " ++
      s!"\"regs\": [{", ".intercalate ((List.range 16).map fun j => jsonStr (hex (s.regs.get64 Reg64.all[j]!)))}], " ++
      s!"\"zmm\": [{", ".intercalate ((List.range 32).map fun j => jsonStr (hex (s.zmms.get512 RegMm.all[j]!)))}], " ++
      s!"\"flags\": [{", ".intercalate flags}], \"mem\": [{", ".intercalate mem}], \"memBase\": {memBase.toNat}, " ++
      s!"\"memFault\": {if outside then "true" else "false"}, " ++
      s!"\"kraken\": [{k0.json}, {k1.json}], \"spec\": [{s0.json}, {s1.json}]" ++ "}"

/-- The command line of `kraken_sdm_diff` (`DiffMain.lean`) and of
`bugfinders/KrakenSDM/tool/fuzz-feed.lean`, with instructions from `src`: `[seed] [count]` runs the
differential test and prints its report; `encodings [seed] [count]` prints instructions and their
encodings; `hw [seed] [count]` (own generator only) prints tests for
`bugfinders/KrakenSDM/tool/hw-diff.py`. -/
def cli (src : Source) (args : List String) : IO UInt32 := do
  let num (k d : Nat) := (args[k]? >>= String.toNat?).getD d
  if args[0]? == some "hw" then
    for l in hwLines (num 1 1) (num 2 1000) do IO.println l
    return 0
  if args[0]? == some "encodings" then
    for l in encodingLines (num 1 1) (num 2 1000) src do IO.println l
    return 0
  let st := runTests (num 0 1) (num 1 1000) (src := src)
  IO.println st.report
  return if st.failed then 1 else 0

end KrakenSDM.Diff
