module

public import KrakenSDM.Isa
public import KrakenSDM.Generated.Types
public import Kraken.Mem

/-!
# The machine the generated code runs on

Hand-written, trusted (see `TRUST.md`). Intel's spec declares its architectural state but does not
publish it all (the general-purpose and vector registers, `RFLAGS`, the control registers and
`IA32_EFER` are missing), and some functions it does publish are replaced here by a coarser model
(memory access, instruction fetch). Everything else the generated code calls is translated.

The model covers 64-bit mode only. Where the spec would do something this model does not cover,
the code here fails (`Outcome.fail`) instead of guessing, so that a proof cannot rely on it.
-/

@[expose] public section

namespace KrakenSDM.Spec

open Std

/-- Architectural state. Registers whose spec type is `Bits(n)` are stored as `BitVec n`. -/
structure St where
  /-- RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8..R31, in encoding order. -/
  gpr : Fin 32 → BitVec 64
  zmm : Fin 32 → BitVec 512
  /-- The opmask registers `k0`–`k7` (EVEX). Kraken never masks: its EVEX instructions select
  `k0`, which means "no mask" and is not read (`Read_Mask`). -/
  k : Fin 8 → BitVec 64
  rflags : BitVec 64
  rip : BitVec 64
  cr0 : BitVec 64
  cr3 : BitVec 64
  cr4 : BitVec 64
  efer : BitVec 64
  xcr0 : BitVec 64
  cpl : Int
  cs : Segment
  ds : Segment
  ss : Segment
  /-- Read only by segment-override prefixes, which no encoding in scope has. -/
  es : Segment
  fs : Segment
  gs : Segment
  /-- Data memory: a missing byte is a non-present page. -/
  mem : Mem 64
  /-- Instruction bytes, by linear address. -/
  code : Mem 64
  nextIp : BitVec 64
  branchTaken : Bool
  defaultErrorCode : BitVec 32
  cpuidLa57 : Bool
  cpuidLam : Bool
  /-- `CPUID.(EAX=07H,ECX=1):EAX.LASS`: linear-address space separation. -/
  cpuidLass : Bool
  /-- `DR7`: which data breakpoints are enabled. Breakpoints are not modelled, so an access fails
  when one is (`Check_Data_Read_Breakpoint`). -/
  dr7 : BitVec 64
  /-- `CPUID.(EAX=07H,ECX=1):EDX.APX_F`: read only when decoding an EVEX prefix, which no form in
  scope has. -/
  cpuidApxF : Bool
  flat4G : Bool
  /-- `Config::Feature_LAM_Moffs_Displacement`: whether linear-address masking applies to a `moffs`
  address (`Direct_Memory_Offset`). An implementation choice the spec leaves open; unconstrained by
  `Inv`. -/
  lamMoffs : Bool := false
  /-- `CPUID.(EAX=07H,ECX=0):EBX.SHA[bit 29]`: the SHA extensions. -/
  cpuidSha : Bool
  /-- `CPUID.(EAX=07H,ECX=0):EBX.ADX[bit 19]`: the ADX extensions (`adcx`, `adox`). -/
  cpuidAdx : Bool
  /-- `CPUID.(EAX=07H,ECX=0):EBX.BMI2[bit 8]`: the BMI2 extensions (`mulx`). -/
  cpuidBmi2 : Bool
  /-- `CPUID.(EAX=07H,ECX=0):EBX.BMI1[bit 3]`: the BMI1 extensions (`tzcnt`). -/
  cpuidBmi1 : Bool
  /-- `CPUID.(EAX=80000001H):ECX.LZCNT[bit 5]`: `lzcnt`. -/
  cpuidLzcnt : Bool
  /-- `MXCSR`, the SSE control and status register (SDM Volume 1, section 10.2.3). -/
  mxcsr : BitVec 32
  /-- `Repeat_String_Operation`: a `rep` string instruction has iterations left. -/
  repeatString : Bool := false

abbrev M := StateT St Outcome

def update {α} (f : Fin 32 → α) (i : Fin 32) (v : α) : Fin 32 → α := fun j => if j = i then v else f j

/-- `x` at width `n`; a spec value of the wrong width is a translation error. -/
def Bits.as (n : Nat) (x : Bits) : Outcome (BitVec n) :=
  if h : x.w = n then .ok (h ▸ x.v) else .fail s!"width {x.w}, expected {n}"

-- Registers -------------------------------------------------------------------------------------

def gprRead (i : Fin 32) : M Bits := do return ⟨64, (← get).gpr i⟩

def gprWrite (i : Fin 32) (v : Bits) : M Unit := do
  let v ← Bits.as 64 v
  modify fun s => { s with gpr := update s.gpr i v }

/-- Bits `[lo, lo + w)` of a general-purpose register. -/
def gprPartRead (i : Fin 32) (lo w : Nat) : M Bits := do
  return Sliceable.slice (← gprRead i) lo w

def gprPartWrite (i : Fin 32) (lo w : Nat) (v : Bits) : M Unit := do
  let _ ← Bits.as w v
  gprWrite i (Isa.setSlice (← gprRead i) lo w v)

def RAX := gprRead 0
def RCX := gprRead 1
def RDX := gprRead 2
def RBX := gprRead 3
def RSP := gprRead 4
def RBP := gprRead 5
def RSI := gprRead 6
def RDI := gprRead 7
def R8 := gprRead 8
def R9 := gprRead 9
def R10 := gprRead 10
def R11 := gprRead 11
def R12 := gprRead 12
def R13 := gprRead 13
def R14 := gprRead 14
def R15 := gprRead 15
def R16 := gprRead 16
def R17 := gprRead 17
def R18 := gprRead 18
def R19 := gprRead 19
def R20 := gprRead 20
def R21 := gprRead 21
def R22 := gprRead 22
def R23 := gprRead 23
def R24 := gprRead 24
def R25 := gprRead 25
def R26 := gprRead 26
def R27 := gprRead 27
def R28 := gprRead 28
def R29 := gprRead 29
def R30 := gprRead 30
def R31 := gprRead 31
def RAX_write := gprWrite 0
def RCX_write := gprWrite 1
def RDX_write := gprWrite 2
def RBX_write := gprWrite 3
def RSP_write := gprWrite 4
def RBP_write := gprWrite 5
def RSI_write := gprWrite 6
def RDI_write := gprWrite 7
def R8_write := gprWrite 8
def R9_write := gprWrite 9
def R10_write := gprWrite 10
def R11_write := gprWrite 11
def R12_write := gprWrite 12
def R13_write := gprWrite 13
def R14_write := gprWrite 14
def R15_write := gprWrite 15
def R16_write := gprWrite 16
def R17_write := gprWrite 17
def R18_write := gprWrite 18
def R19_write := gprWrite 19
def R20_write := gprWrite 20
def R21_write := gprWrite 21
def R22_write := gprWrite 22
def R23_write := gprWrite 23
def R24_write := gprWrite 24
def R25_write := gprWrite 25
def R26_write := gprWrite 26
def R27_write := gprWrite 27
def R28_write := gprWrite 28
def R29_write := gprWrite 29
def R30_write := gprWrite 30
def R31_write := gprWrite 31

def AL := gprPartRead 0 0 8
def CL := gprPartRead 1 0 8
def DL := gprPartRead 2 0 8
def BL := gprPartRead 3 0 8
def AH := gprPartRead 0 8 8
def CH := gprPartRead 1 8 8
def DH := gprPartRead 2 8 8
def BH := gprPartRead 3 8 8
def SPL := gprPartRead 4 0 8
def BPL := gprPartRead 5 0 8
def SIL := gprPartRead 6 0 8
def DIL := gprPartRead 7 0 8
def AX := gprPartRead 0 0 16
def DX := gprPartRead 2 0 16
def AL_write := gprPartWrite 0 0 8
def CL_write := gprPartWrite 1 0 8
def DL_write := gprPartWrite 2 0 8
def BL_write := gprPartWrite 3 0 8
def AH_write := gprPartWrite 0 8 8
def CH_write := gprPartWrite 1 8 8
def DH_write := gprPartWrite 2 8 8
def BH_write := gprPartWrite 3 8 8
def SPL_write := gprPartWrite 4 0 8
def BPL_write := gprPartWrite 5 0 8
def SIL_write := gprPartWrite 6 0 8
def DIL_write := gprPartWrite 7 0 8
def AX_write := gprPartWrite 0 0 16
def DX_write := gprPartWrite 2 0 16

def regIndex (i : Int) : Outcome (Fin 32) :=
  if h : 0 ≤ i ∧ i < 32 then .ok ⟨i.toNat, by omega⟩ else .fail s!"register index {i}"

def ZMM (i : Int) : M Bits := do
  let i ← regIndex i
  return ⟨512, (← get).zmm i⟩

def ZMM_write (i : Int) (v : Bits) : M Unit := do
  let i ← regIndex i
  let v ← Bits.as 512 v
  modify fun s => { s with zmm := update s.zmm i v }

-- EVEX ------------------------------------------------------------------------------------------

/-- `K[i]`, the opmask register `ki`. No form in scope writes one. -/
def K (i : Int) : M Bits := do
  if h : 0 ≤ i ∧ i < 8 then return ⟨64, (← get).k ⟨i.toNat, by omega⟩⟩
  else Isa.fail s!"opmask register index {i}"

/-! Registers with fields. The spec does not publish their layouts; these follow the SDM
(Volume 3A, sections 2.3 and 2.5, and Volume 1, section 3.4.3). Only fields the model uses are
listed. -/

abbrev RFLAGS_Type := Bits
abbrev CR0_Type := Bits
abbrev CR3_Type := Bits
abbrev CR4_Type := Bits
abbrev IA32_EFER_Type := Bits
abbrev XCR0_Type := Bits
abbrev IA32_U_CET_Type := Bits
abbrev MXCSR_Type := Bits

def RFLAGS_Type.CF (x : RFLAGS_Type) : Bits := Sliceable.slice x 0 1
def RFLAGS_Type.PF (x : RFLAGS_Type) : Bits := Sliceable.slice x 2 1
def RFLAGS_Type.AF (x : RFLAGS_Type) : Bits := Sliceable.slice x 4 1
def RFLAGS_Type.ZF (x : RFLAGS_Type) : Bits := Sliceable.slice x 6 1
def RFLAGS_Type.SF (x : RFLAGS_Type) : Bits := Sliceable.slice x 7 1
def RFLAGS_Type.DF (x : RFLAGS_Type) : Bits := Sliceable.slice x 10 1
def RFLAGS_Type.OF (x : RFLAGS_Type) : Bits := Sliceable.slice x 11 1
def RFLAGS_Type.VM (x : RFLAGS_Type) : Bits := Sliceable.slice x 17 1
def RFLAGS_Type.AC (x : RFLAGS_Type) : Bits := Sliceable.slice x 18 1
def RFLAGS_Type.set_CF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 0 1 v
def RFLAGS_Type.set_PF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 2 1 v
def RFLAGS_Type.set_AF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 4 1 v
def RFLAGS_Type.set_ZF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 6 1 v
def RFLAGS_Type.set_SF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 7 1 v
def RFLAGS_Type.set_DF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 10 1 v
def RFLAGS_Type.set_OF (x : RFLAGS_Type) (v : Bits) : RFLAGS_Type := Isa.setSlice x 11 1 v
def CR0_Type.PE (x : CR0_Type) : Bits := Sliceable.slice x 0 1
def CR0_Type.EM (x : CR0_Type) : Bits := Sliceable.slice x 2 1
def CR0_Type.TS (x : CR0_Type) : Bits := Sliceable.slice x 3 1
def CR0_Type.AM (x : CR0_Type) : Bits := Sliceable.slice x 18 1
def CR0_Type.PG (x : CR0_Type) : Bits := Sliceable.slice x 31 1
def CR3_Type.LAM_U57 (x : CR3_Type) : Bits := Sliceable.slice x 61 1
def CR3_Type.LAM_U48 (x : CR3_Type) : Bits := Sliceable.slice x 62 1
def CR4_Type.PAE (x : CR4_Type) : Bits := Sliceable.slice x 5 1
def CR4_Type.OSFXSR (x : CR4_Type) : Bits := Sliceable.slice x 9 1
def CR4_Type.OSXMMEXCPT (x : CR4_Type) : Bits := Sliceable.slice x 10 1
def CR4_Type.LA57 (x : CR4_Type) : Bits := Sliceable.slice x 12 1
def CR4_Type.CET (x : CR4_Type) : Bits := Sliceable.slice x 23 1
def CR4_Type.SMAP (x : CR4_Type) : Bits := Sliceable.slice x 21 1
def CR4_Type.LAM_SUP (x : CR4_Type) : Bits := Sliceable.slice x 28 1
def CR4_Type.LASS (x : CR4_Type) : Bits := Sliceable.slice x 27 1
def IA32_EFER_Type.LME (x : IA32_EFER_Type) : Bits := Sliceable.slice x 8 1
def IA32_EFER_Type.LMA (x : IA32_EFER_Type) : Bits := Sliceable.slice x 10 1
def XCR0_Type.AVX (x : XCR0_Type) : Bits := Sliceable.slice x 2 1
def XCR0_Type.ZMM_Hi256 (x : XCR0_Type) : Bits := Sliceable.slice x 6 1
def XCR0_Type.Hi16_ZMM (x : XCR0_Type) : Bits := Sliceable.slice x 7 1
def XCR0_Type.APX_F (x : XCR0_Type) : Bits := Sliceable.slice x 19 1
/-! `MXCSR` (SDM Volume 1, section 10.2.3, Figure 10-3). `DAZ16` and `FTZ16`, which the spec reads
for 16-bit floating point only, have no accessor: their positions are not published at the pin
(GAP-12). -/
def MXCSR_Type.Exception_Flags (x : MXCSR_Type) : Bits := Sliceable.slice x 0 6
def MXCSR_Type.DAZ (x : MXCSR_Type) : Bits := Sliceable.slice x 6 1
def MXCSR_Type.Exception_Masks (x : MXCSR_Type) : Bits := Sliceable.slice x 7 6
def MXCSR_Type.OM (x : MXCSR_Type) : Bits := Sliceable.slice x 10 1
def MXCSR_Type.UM (x : MXCSR_Type) : Bits := Sliceable.slice x 11 1
def MXCSR_Type.RC (x : MXCSR_Type) : Bits := Sliceable.slice x 13 2
def MXCSR_Type.FTZ (x : MXCSR_Type) : Bits := Sliceable.slice x 15 1
def MXCSR_Type.set_Exception_Flags (x : MXCSR_Type) (v : Bits) : MXCSR_Type := Isa.setSlice x 0 6 v
def IA32_U_CET_Type.SH_STK_EN (x : IA32_U_CET_Type) : Bits := Sliceable.slice x 0 1
def IA32_U_CET_Type.ENDBR_EN (x : IA32_U_CET_Type) : Bits := Sliceable.slice x 2 1
def IA32_U_CET_Type.NO_TRACK_EN (x : IA32_U_CET_Type) : Bits := Sliceable.slice x 4 1
def IA32_U_CET_Type.SUPPRESS (x : IA32_U_CET_Type) : Bits := Sliceable.slice x 11 1

def RFLAGS : M RFLAGS_Type := do return ⟨64, (← get).rflags⟩
def RFLAGS_write (v : RFLAGS_Type) : M Unit := do
  let v ← Bits.as 64 v
  modify fun s => { s with rflags := v }
def CR0 : M CR0_Type := do return ⟨64, (← get).cr0⟩
def CR3 : M CR3_Type := do return ⟨64, (← get).cr3⟩
def CR4 : M CR4_Type := do return ⟨64, (← get).cr4⟩
def IA32_EFER : M IA32_EFER_Type := do return ⟨64, (← get).efer⟩
def XCR0 : M XCR0_Type := do return ⟨64, (← get).xcr0⟩
def MXCSR : M MXCSR_Type := do return ⟨32, (← get).mxcsr⟩
def MXCSR_write (v : MXCSR_Type) : M Unit := do
  let v ← Bits.as 32 v
  modify fun s => { s with mxcsr := v }

def RIP : M Bits := do return ⟨64, (← get).rip⟩
def RIP_write (v : Bits) : M Unit := do
  let v ← Bits.as 64 v
  modify fun s => { s with rip := v }
def Next_IP : M Bits := do return ⟨64, (← get).nextIp⟩
def Next_IP_write (v : Bits) : M Unit := do
  let v ← Bits.as 64 v
  modify fun s => { s with nextIp := v }
def Branch_Taken : M Bool := do return (← get).branchTaken
def Branch_Taken_write (v : Bool) : M Unit := modify fun s => { s with branchTaken := v }
def Default_Error_Code : M Bits := do return ⟨32, (← get).defaultErrorCode⟩
def Repeat_String_Operation : M Bool := do return (← get).repeatString
def Repeat_String_Operation_write (v : Bool) : M Unit := modify fun s => { s with repeatString := v }

/-- `Get_Repeat_String_Stride(operand_size, count)`, published as a signature only: how many of the
`count` remaining iterations of a `rep` string instruction one step runs. The spec leaves the choice
to the processor (fast strings, interrupt windows), so this is any value from 1 to `count`. -/
def Get_Repeat_String_Stride (_operand_size count : Int) : M Int := do
  unless 0 < count do Isa.fail s!"repeat string stride for count {count}"
  let x ← Isa.unspec 64
  return 1 + (x.v.toNat : Int) % count
def CPL : M Int := do return (← get).cpl
def CS : M Segment := do return (← get).cs
def DS : M Segment := do return (← get).ds
def SS : M Segment := do return (← get).ss
def ES : M Segment := do return (← get).es
def FS : M Segment := do return (← get).fs
def GS : M Segment := do return (← get).gs
def CPUID_LA57 : M Bool := do return (← get).cpuidLa57
def CPUID_LAM : M Bool := do return (← get).cpuidLam
def CPUID_LASS : M Bool := do return (← get).cpuidLass
def CPUID_APX_F : M Bool := do return (← get).cpuidApxF
def CPUID_SHA : M Bool := do return (← get).cpuidSha
def CPUID_ADX : M Bool := do return (← get).cpuidAdx
def CPUID_BMI2 : M Bool := do return (← get).cpuidBmi2
def CPUID_BMI1 : M Bool := do return (← get).cpuidBmi1
def CPUID_LZCNT : M Bool := do return (← get).cpuidLzcnt
def Config.Feature_4G_Limit_Treated_As_Flat_Segment : M Bool := do return (← get).flat4G
def Config.Feature_LAM_Moffs_Displacement : M Bool := do return (← get).lamMoffs
/-- `Config::MODEP5`, read only by the decode checks of `LOOPE`/`LOOPNE` (`E1`/`E0`), which raise
#UD when it is set. The spec does not publish it; it is XED's chip mode for the original Pentium
(P5), on which an `F2`/`F3` prefix chooses between `LOOPE` and `LOOPNE`. No P5 processor has 64-bit
mode (`Inv.longMode`), so it is false here (`TRUST.md`). -/
def Config.MODEP5 : M Bool := do return false

/-! CET (shadow stacks and indirect-branch tracking) is not modelled. The spec reaches its state
only when `CR4.CET` is set (`CET::Is_Shadow_Stack_Enabled`, `Is_End_Branch_Enabled_And_Not_Suppressed`,
translated), which `Inv.noCet` excludes (GAP-5); these fail. -/

def IA32_CET (_ : Int) : M IA32_U_CET_Type := Isa.fail "CET is not modelled"
def SSP : M Bits := Isa.fail "CET is not modelled"
def SSP_write (_ : Bits) : M Unit := Isa.fail "CET is not modelled"
def cet_Shadow_Stack_Push (_ : Bits) (_ : Bits) : M Bits := Isa.fail "CET is not modelled"
def cet_Check_Return_RIP (_ : Int) (_ : Bits) : M Bits := Isa.fail "CET is not modelled"
def cet_Set_Tracker_Status (_ : Int) : M Unit := Isa.fail "CET is not modelled"

-- Memory ------------------------------------------------------------------------------------------

/-! The spec's `Logical_Mem_Read`, `Logical_Mem_Write`, `Translate_Logical_To_Linear` and
`Push_Stack` are translated: segmentation, canonicality (with linear-address masking), alignment
checking and LASS are Intel's code. What follows replaces what lies below them: paging is the
identity on present bytes (`St.mem`: a missing byte is a non-present page, #PF), and data
breakpoints and locked accesses, which are not modelled, fail. -/

/-- Whether `CS` is a 64-bit code segment with long mode active: the spec's
`Is_64Bit_Code_Segment(CS)`, restated because the environment precedes the generated code. -/
def inMode64 : M Bool := do
  let s ← get
  let d := s.cs.descriptor
  return Isa.Is_All_Ones (← IA32_EFER).LMA && Isa.Is_All_Ones (Sliceable.slice d 44 1) &&
    Isa.Is_All_Ones (Sliceable.slice d 43 1) && Isa.Is_All_Ones (Sliceable.slice d 53 1) &&
    Isa.Is_Zero (Sliceable.slice d 54 1)

/-- Canonical with respect to the paging mode, without linear-address masking (instruction
fetch, which the spec never masks). -/
def isCanonical (a : BitVec 64) : M Bool := do
  let n := if Isa.Is_All_Ones (← CR4).LA57 then 57 else 48
  return (a.setWidth n).signExtend 64 == a

def readBytes (m : Mem 64) (a : BitVec 64) (n : Nat) : Outcome (BitVec (8 * n)) :=
  match m.loadBytes a n with
  | some bs => .ok (BitVec.ofNat (8 * n) (bs.foldr (fun b acc => b.toNat + 256 * acc) 0))
  | none => Isa.raise 14

/-- Paging: the physical address is the linear one, and the access faults (#PF) unless every
byte is present in `St.mem`. Each byte of a write must be present too. -/
def Translate_Linear_To_Physical (linear : Address_Translation) (_ : Memory_Access_Type) :
    M Address_Translation := do
  let a ← Bits.as 64 linear.linear_address
  let _ ← readBytes (← get).mem a linear.num_bytes.toNat
  return { linear with translation1 := { linear.translation1 with physical_address := ⟨64, a⟩ } }

def Physical_Mem_Read (physical : Address_Translation) (size : Int) : M Bits := do
  let n := (size / 8).toNat
  let a ← Bits.as 64 physical.translation1.physical_address
  return ⟨8 * n, ← readBytes (← get).mem a n⟩

def Physical_Mem_Write (physical : Address_Translation) (size : Int) (value : Bits) : M Unit := do
  let n := (size / 8).toNat
  let a ← Bits.as 64 physical.translation1.physical_address
  let bytes := (List.range n).map fun i => (value.v >>> (8 * i)).toNat.toUInt8
  modify fun s => { s with mem := s.mem.storeBytes a bytes }

/-- Whether any of the four breakpoints is enabled in `DR7` (`L0`..`L3`, `G0`..`G3`). -/
def breakpointsEnabled : M Bool := do return ((← get).dr7 &&& 0xFF) != 0

def Check_Data_Read_Breakpoint (_ : Bits) (_ : Int) : M Unit := do
  if ← breakpointsEnabled then Isa.fail "data breakpoints are not modelled"

def Check_Data_Write_Breakpoint (_ : Bits) (_ : Int) : M Unit := do
  if ← breakpointsEnabled then Isa.fail "data breakpoints are not modelled"

def Check_UC_Lock (_ : Memory_Type) : M Unit := Isa.fail "locked accesses are not modelled"
def Check_Split_Lock (_ : Bits) (_ : Int) : M Unit := Isa.fail "locked accesses are not modelled"
def Check_Bus_Lock_Trap (_ : Bits) (_ : Int) (_ : Memory_Type) : M Unit :=
  Isa.fail "locked accesses are not modelled"

set_option linter.unusedVariables false in
def Unimplemented_Feature (name : String) (continue_with_step : Bool := false) (fuzz_result : Bool := true) :
    M Unit := Isa.fail s!"unimplemented in the spec: {name}"

/-- Instruction fetch: the 15-byte limit, canonicality, and the bytes from `St.code`. -/
def Mem_Fetch (rip : Bits) (size : Int) : M Bits := do
  let n := (size / 8).toNat
  if Isa.Unsigned (rip - (← RIP) + (n : Int)) > 15 then Isa.raise 13
  unless ← inMode64 do Isa.fail "only 64-bit mode is modelled"
  let a ← Bits.as 64 rip
  for i in List.range n do
    unless ← isCanonical (a + BitVec.ofNat 64 i) do Isa.raise 13
  return ⟨8 * n, ← readBytes (← get).code a n⟩

-- Floating point ---------------------------------------------------------------------------------

/-! The spec's IEEE 754 library. `FP::Arithmetic` and `FP::Unpack` are translated, but what they
call is not published: the types `UFloat(E, N)` (a floating-point value with the flags of the
operation that produced it), `RoundingContext(E, N)` and `Rounding_Mode`, and the functions
`IEEE754Context`, `PFloat`, `PFloatUnpack`, `ContextZero`, `UFloatRound`, `UFloatAdd`, `UFloatSub`,
`UFloatMul`, `UFloatDiv`, the `UFloatIs*` predicates, and `FP::Pack` (a signature only). This model
covers IEEE 754 binary32 with round-to-nearest-even and without flushing subnormals to zero; any
other format, rounding mode or flushing fails, and so do multiplication and division. A value is its
binary32 encoding, which keeps a NaN's sign and payload. The arithmetic is Lean core's `Float32`
(a kernel-transparent IEEE 754 model, `Float.Model`); the result's flags are computed from the exact
value of the operation. `TRUST.md` lists each function with what it models. -/

/-- The exponent field of a binary32 encoding. -/
def f32Exp (b : BitVec 32) : BitVec 8 := b.extractLsb' 23 8

/-- The fraction field of a binary32 encoding (the significand without its implicit bit). -/
def f32Frac (b : BitVec 32) : BitVec 23 := b.extractLsb' 0 23

def f32IsNaN (b : BitVec 32) : Bool := f32Exp b == BitVec.allOnes 8 && f32Frac b != 0
def f32IsInf (b : BitVec 32) : Bool := f32Exp b == BitVec.allOnes 8 && f32Frac b == 0

/-- A finite binary32 value as a multiple of `2^-149`, the least positive subnormal. Every finite
binary32 value is one, so the exact sum or difference of two is one too. -/
def f32Scaled (b : BitVec 32) : Int :=
  let e := (f32Exp b).toNat
  let f := (f32Frac b).toNat
  let m : Int := if e = 0 then f else (f + 2 ^ 23) * 2 ^ (e - 1)
  if b.msb then -m else m

inductive Rounding_Mode where
  | RNE | RTN | RTP | RTZ
  deriving DecidableEq, Inhabited, Repr

/-- `RoundingContext(E, N)`: the format is binary32, the only one `IEEE754Context` accepts. -/
structure RoundingContext where
  rm : Rounding_Mode := .RNE
  flush_subnormals : Bool := false
  deriving Inhabited

/-- `UFloat(E, N)`: a binary32 value, with the IEEE 754 flags of the operation that produced it:
`invalid`, `overflow`, `underflow` and `inexact`, and `inexact_significand`, whether the result
lost precision even with an unbounded exponent range. -/
structure UFloat where
  bits : BitVec 32
  invalid : Bool := false
  overflow : Bool := false
  underflow : Bool := false
  inexact : Bool := false
  inexact_significand : Bool := false
  deriving Inhabited

/-- `PFloat(E, N)`: a binary32 encoding. -/
structure PFloat where
  bits : BitVec 32

def UFloat.isnan (u : UFloat) : Bool := f32IsNaN u.bits
def UFloat.isinf (u : UFloat) : Bool := f32IsInf u.bits
def UFloat.sign (u : UFloat) : Bool := u.bits.msb

/-- The context for format `(E, N)`, with round-to-nearest-even and no flushing. -/
def IEEE754Context (e n : Int) : Outcome RoundingContext :=
  if e = 8 ∧ n = 32 then .ok {} else Isa.fail s!"floating-point format ({e}, {n}) is not modelled"

def pfloatOf (x : Bits) (_ : RoundingContext) : Outcome PFloat := do return ⟨← Bits.as 32 x⟩
def PFloatUnpack (p : PFloat) : UFloat := { bits := p.bits }
def ContextZero (_ : RoundingContext) (sign : Bool) : UFloat :=
  { bits := if sign then 0x80000000#32 else 0#32 }
def UFloat.pack (u : UFloat) : Bits := ⟨32, u.bits⟩

def UFloatIsNaN (u : UFloat) : Bool := u.isnan
/-- A NaN whose most significant fraction bit (bit 22) is clear. -/
def UFloatIsSNaN (u : UFloat) : Bool := u.isnan && !u.bits.getLsbD 22
def UFloatIsInfinite (u : UFloat) : Bool := u.isinf
def UFloatIsZero (u : UFloat) : Bool := f32Exp u.bits == 0 && f32Frac u.bits == 0
def UFloatIsSubnormal (u : UFloat) : Bool := f32Exp u.bits == 0 && f32Frac u.bits != 0
def UFloatIsInexact (u : UFloat) : Bool := u.inexact

/-- Whether the context is the one the model covers. -/
def RoundingContext.covered (c : RoundingContext) : Bool := c.rm == .RNE && !c.flush_subnormals

/-- Rounding a value to its own format: a NaN is quieted (bit 22 set, sign and payload kept), and
any other value, being representable, is unchanged and exact. -/
def UFloatRound (u : UFloat) (ctx : RoundingContext) : Outcome UFloat :=
  if u.isnan then .ok { bits := u.bits ||| 0x400000#32 }
  else if ctx.covered then .ok { bits := u.bits }
  else Isa.fail "only round-to-nearest-even without flushing is modelled"

/-- `x op y` rounded to binary32 for operands that are not NaN (`FP::Arithmetic` handles NaN
operands itself), with `exact` the operation on exact values. The result is `Float32`'s; an invalid
operation (`∞ - ∞`) gives the default NaN `0xFFC00000` ("QNaN floating-point indefinite"). The flags
compare the result with the exact value `s`, a multiple of `2^-149` (`f32Scaled`): the result
overflowed if it is infinite but the operands are not (with round-to-nearest-even, exactly when the
exact value rounded with an unbounded exponent exceeds the largest finite value), and is then
inexact; otherwise it is inexact if it differs from `s`. The significand alone is inexact if `s`
needs more than 24 significant bits. Underflow is tininess (`|s| < 2^-126`) with inexactness;
for a sum or difference it never happens, because a tiny exact sum of binary32 values is a
subnormal, and so representable. -/
def roundedOp (op : Float32 → Float32 → Float32) (exact : Int → Int → Int) (x y : UFloat)
    (ctx : RoundingContext) : Outcome UFloat := do
  unless ctx.covered do Isa.fail "only round-to-nearest-even without flushing is modelled"
  if x.isnan || y.isnan then Isa.fail "NaN operands are handled by the caller"
  let r := (op (.ofBits (.ofBitVec x.bits)) (.ofBits (.ofBitVec y.bits))).toBits.toBitVec
  if f32IsNaN r then return { bits := 0xFFC00000#32, invalid := true }
  if x.isinf || y.isinf then return { bits := r }
  let s := exact (f32Scaled x.bits) (f32Scaled y.bits)
  let sig := s.natAbs % 2 ^ (s.natAbs.log2 + 1 - 24) != 0
  if f32IsInf r then return { bits := r, overflow := true, inexact := true, inexact_significand := sig }
  let inexact := f32Scaled r != s
  return { bits := r, underflow := inexact && s.natAbs < 2 ^ 23, inexact, inexact_significand := sig }

def UFloatAdd (x y : UFloat) (ctx : RoundingContext) : Outcome UFloat := roundedOp (· + ·) (· + ·) x y ctx
def UFloatSub (x y : UFloat) (ctx : RoundingContext) : Outcome UFloat := roundedOp (· - ·) (· - ·) x y ctx
def UFloatMul (_ _ : UFloat) (_ : RoundingContext) : Outcome UFloat :=
  Isa.fail "floating-point multiplication is not modelled"
def UFloatDiv (_ _ : UFloat) (_ : RoundingContext) : Outcome UFloat :=
  Isa.fail "floating-point division is not modelled"

/-- `FP::Get_DAZ(size)`, the spec's code except that `MXCSR.DAZ16` (for `size = 16`), whose bit
position the spec does not publish, fails. -/
def FP_Get_DAZ (size : Int) : M Bool := do
  if size = 16 then Isa.fail "MXCSR.DAZ16/FTZ16: bit position unpublished at the pin"
  return (← MXCSR).DAZ == Isa.bv 1 1

/-- `FP::Get_FTZ(size)`, the spec's code except that `MXCSR.FTZ16` (for `size = 16`), whose bit
position the spec does not publish, fails. -/
def FP_Get_FTZ (size : Int) : M Bool := do
  if size = 16 then Isa.fail "MXCSR.DAZ16/FTZ16: bit position unpublished at the pin"
  return (← MXCSR).FTZ == Isa.bv 1 1

/-- Debug-trap state is not modelled. `FP::Check_Exceptions` clears it only on the way to raising an
unmasked SIMD floating-point exception. -/
def Clear_Debug_Traps : M Unit := Isa.fail "debug traps are not modelled"

-- Forms --------------------------------------------------------------------------------------

/-- The decoder's outputs, which a form's code uses without defining. The decoder itself is not
published; these are the values it passes to the form for one instruction. -/
structure Decode where
  /-- The address of the byte after the opcode (and ModRM byte, if any). -/
  ip : Bits
  context : Instruction_Context
  mod : Bits
  reg : Bits
  rm : Bits
  opcode : Bits
  operand_size : Int
  address_size : Int
  /-- `Stack_Address_Size(SS)`, which is 64 in 64-bit mode. -/
  stack_address_size : Int

/-- What a VEX or EVEX form's encoding string says beyond its map, opcode and mandatory prefix
(`VEX.L0.66.0F.W1`, `EVEX.512.66.0F.W0`, ...), and whether it is the zeroing or the merging form. -/
structure VexForm where
  /-- `VEX.L` or `EVEX.L'L`: 0 for 128 bits (`L0`, `128`), 1 for 256 (`L1`, `256`), 2 for 512 (`L2`,
  `512`), or `none` when the form ignores it (`LIG`). -/
  L : Option Nat
  /-- `VEX.W` or `EVEX.W`, or `none` when the form ignores it (`WIG`). -/
  W : Option Bool
  /-- `EVEX.z`: `some true` for a zeroing-masking form (`_ZERO`), `some false` for a
  merging-masking one (`_MASK`), `none` otherwise. The encoding string leaves it out. -/
  z : Option Bool

/-- The `pp` field of a VEX or EVEX prefix that stands for mandatory prefix `p` (SDM Volume 2,
section 2.3.5.5): none `00`, `66` `01`, `F3` `10`, `F2` `11`. Any other byte gives 4, which no
2-bit field equals. -/
def ppOf : Option Nat → Nat
  | none => 0
  | some 0x66 => 1
  | some 0xF3 => 2
  | some 0xF2 => 3
  | some _ => 4

/-- What a form's encoding string says about its bytes after the prefixes, and its operand size
when the spec's `encoding-size` metadata fixes it (`8` for byte forms, `64` for near branches);
`FormName.encoding` is generated from the spec. `modrm` is `none` without a ModRM byte, `some none`
for `/r`, and `some (some n)` for `/n`. `plusR` is set for the SDM's `+r` opcodes (`B8+r`): the low
three bits of the opcode byte name a register, and `opcode` is the byte with them clear. `memory` says whether `ModRM.r/m` is a memory operand
(`mod` is not 3) or a register (`mod` is 3), which the encoding string leaves out; it is read from
whether the form computes an effective address. -/
structure FormEncoding where
  mandatoryPrefix : Option Nat
  map : Instruction_Map
  opcode : Nat
  plusR : Bool
  modrm : Option (Option Nat)
  memory : Bool
  operandSize : Option Int
  /-- The SDM's "d64" and "f64" opcode attributes (Volume 2, Appendix A.2.5): in 64-bit mode the
  operand size is 64 where the prefixes would give 32. The spec's metadata leaves them out; they are
  listed in `translate/manifest.py` (`DEFAULT64`). -/
  default64 : Bool
  /-- `none` for a legacy form; for a VEX or EVEX form (one whose map is a VEX or EVEX map), what
  its encoding string says of the VEX or EVEX prefix. -/
  vex : Option VexForm := none
  /-- The scale `N` of an 8-bit displacement: 1, or for an EVEX form the `N` of its compressed
  displacement (disp8*N), the `disp8n` its code passes to `Effective_Address` with `EVEX.b = 0`.
  Read only by the encoder; `decodeForm` ignores it, and the form computes its own. -/
  disp8n : Nat := 1

/-! Exception conditions (`<exception_check>`). The spec names them without defining them; each
is read from its name. -/

def cond_LockPrefix (c : Instruction_Context) : M Bool := return c.lock_prefix_present
def cond_REP_Not0 (c : Instruction_Context) : M Bool := return c.rep_prefix != 0
def cond_VEX_W_0 (c : Instruction_Context) : M Bool := return c.rex_w.v.toNat == 0
def cond_VEX_W_1 (c : Instruction_Context) : M Bool := return c.rex_w.v.toNat == 1
/-- `VEX_L_1`: #UD when `VEX.L` is 1. -/
def cond_VEX_L_1 (c : Instruction_Context) : M Bool := return c.vex_LL.v.toNat == 1
def cond_OSZ_Prefix (c : Instruction_Context) : M Bool := return c.osz_prefix_present
def cond_CR4_OSFXSR_0 (_ : Instruction_Context) : M Bool := do return Isa.Is_Zero (← CR4).OSFXSR
def cond_CR0_EM_1 (_ : Instruction_Context) : M Bool := do return Isa.Is_All_Ones (← CR0).EM
def cond_CR0_TS_1 (_ : Instruction_Context) : M Bool := do return Isa.Is_All_Ones (← CR0).TS
/-- `CPUID(ADX)`: #UD when the processor lacks the ADX extensions. -/
def «cond_CPUID(ADX)» (_ : Instruction_Context) : M Bool := do return !(← CPUID_ADX)
/-- `CPUID(SHA)`: #UD when the processor lacks the SHA extensions. -/
def «cond_CPUID(SHA)» (_ : Instruction_Context) : M Bool := do return !(← CPUID_SHA)
/-- `CPUID(BMI2)`: #UD when the processor lacks the BMI2 extensions. -/
def «cond_CPUID(BMI2)» (_ : Instruction_Context) : M Bool := do return !(← CPUID_BMI2)
/-- `CPUID(BMI1)`: #UD when the processor lacks the BMI1 extensions. -/
def «cond_CPUID(BMI1)» (_ : Instruction_Context) : M Bool := do return !(← CPUID_BMI1)

/-! VEX forms (SDM Volume 2, section 2.8, exception class tables). -/

def CR4_Type.OSXSAVE (x : CR4_Type) : Bits := Sliceable.slice x 18 1
def XCR0_Type.SSE (x : XCR0_Type) : Bits := Sliceable.slice x 1 1
/-- `ModeRealOrVirtual`: #UD in real-address or virtual-8086 mode, that is, when the spec's
`Current_Mode()` is `Real_Address_Mode` (`CR0.PE` clear) or `Virtual_8086_Mode` (`IA32_EFER.LMA`
clear and `RFLAGS.VM` set). -/
def cond_ModeRealOrVirtual (_ : Instruction_Context) : M Bool := do
  if Isa.Is_Zero (← CR0).PE then return true
  if Isa.Is_All_Ones (← IA32_EFER).LMA then return false
  return Isa.Is_All_Ones (← RFLAGS).VM
/-- `CR4_OSXSAVE_0`: #UD unless the operating system has enabled XSAVE (`CR4.OSXSAVE`). -/
def cond_CR4_OSXSAVE_0 (_ : Instruction_Context) : M Bool := do return Isa.Is_Zero (← CR4).OSXSAVE
/-- `XCR0_AVX_0`: #UD unless the operating system has enabled the SSE and AVX state, "XCR0[2:1] ≠
11b" in the SDM's exception tables. (`XSETBV` cannot set `XCR0.AVX` without `XCR0.SSE`.) -/
def cond_XCR0_AVX_0 (_ : Instruction_Context) : M Bool := do
  let x ← XCR0
  return Isa.Is_Zero x.AVX || Isa.Is_Zero x.SSE

/-- `body` run again while it leaves `Repeat_String_Operation` set, at most `fuel` times. -/
def repeatLoop (body : M Unit) : Nat → M Unit
  | 0 => Isa.fail "repeat string operation out of fuel"
  | fuel + 1 => do
    body
    if ← Repeat_String_Operation then repeatLoop body fuel

/-- A `rep` string form (one that writes `Repeat_String_Operation`), as the spec's `Step` runs it:
while the form leaves `Repeat_String_Operation` set, `Step` leaves `RIP` alone and the next `Step`
decodes and runs the same instruction again. Decoding reads only the code, `RIP` and the segment
registers, which these forms do not write, so it decodes the same way each time, and this runs the
form again with the same decoder outputs (`TRUST.md`). The flag is cleared first, as it is between
instructions. Each run with the flag left set lowers the count by at least one, so `fuel`
(`2^address_size`) is never exhausted. -/
def repeatForm (fuel : Nat) (body : M Unit) : M Unit := do
  Repeat_String_Operation_write false
  repeatLoop body fuel

/-- **Errata override** (`TRUST.md`, "Errata overrides"): a `rep` string instruction at a 32-bit
address size with a zero count. The SDM writes no register; processors differ, and each outcome
here was observed (kraken PR #247; Linux KVM commit 428e3d08574b):
- nothing written (AMD);
- `RCX` written back as a 32-bit register, clearing its upper half (older Intel);
- `RCX` and the pointer registers `ptrs` written back so (recent Intel).
Exactly these three outcomes are allowed, as an UNSPECIFIED choice. Any other address size or count
leaves the state alone. -/
def repZeroCount32 (address_size : Int) (ptrs : List (Fin 32)) : M Unit := do
  if address_size == 32 then
    if Isa.Is_Zero (Sliceable.slice (← RCX) (0 : Int) (32 : Int)) then
      let x ← Isa.unspec 2
      if x.v.toNat != 0 then
        for r in (if x.v.toNat == 1 then [1] else 1 :: ptrs) do
          gprWrite r (Isa.Zero_Extend (Sliceable.slice (← gprRead r) (0 : Int) (32 : Int)) 64)

/-- A `rep` string form with the zero-count errata override applied first: `repZeroCount32`, then
`repeatForm` with fuel `2^address_size`. With a zero count the form itself writes nothing but
`Next_IP` and the flag, so applying the override before the form changes only the order relative
to the form's faults (a `LOCK` or `REX2` prefix, which no encoding here has). -/
def repeatFormErrata (address_size : Int) (ptrs : List (Fin 32)) (body : M Unit) : M Unit := do
  repZeroCount32 address_size ptrs
  repeatForm (2 ^ address_size.toNat) body

/-- One instruction as the spec's `Step` runs it in 64-bit mode, for the forms in scope: reset
`Branch_Taken` and `Default_Error_Code`, run the form, and move `RIP` to `Next_IP` unless the form
branched. (`Step`'s event, debug and `MSRLIST` handling is out of scope; its string repeat is
`repeatForm`'s.) -/
def step (form : M Unit) : M Unit := do
  Branch_Taken_write false
  modify fun s => { s with defaultErrorCode := 0 }
  form
  unless (← Branch_Taken) do RIP_write (← Next_IP)

end KrakenSDM.Spec
