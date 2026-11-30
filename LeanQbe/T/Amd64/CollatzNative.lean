module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Examples.CollatzNative
public import LeanQbe.T.Amd64.Asm.JitBridge
public import LeanQbe.T.Amd64.Asm.LayoutElab
public import LeanQbe.T.MainCertProof
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.MainCertElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Asm.JitImage
meta import LeanQbe.T.Amd64.Asm.JitBridge
meta import LeanQbe.T.Examples.CollatzNative

/-!
# Verified x86-64 Machine-Code Collatz Checker (`LeanQbe.T.Amd64.CollatzNative`)

Compiles `collatzMod` through LeanQbe's verified x86-64 compiler + verified assembler to a
concrete position-independent `CodeImage` (`collatzImage`, 99 bytes, 0 relocs), instantiates
a sound operational `NativeSem` (`x64Sem`) over `Kraken.X64.Executable.step` proving `wp_mono`,
`wp_sound`, and `wp_total`, and proves `collatzImage_spec` + `collatz_nonvacuous`
(`<= std3`, `0` `@[extern]`, `0` custom `axiom`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.CollatzNative

open Std Std.ExtHashMap
open Kraken Kraken.X64
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Asm LeanQbe.T.Asm
open LeanQbe.T.Examples.CollatzNative

/-! ## 1. Verified Compilation & Kernel-Checked Machine-Code Image -/

compile_linked_chunks! collatzCert
  x64Target x64Layout x64LegalTarget x64LabelClean collatzMod 1 (compile := true)

assemble_lit! collatzLmRaw collatzCert.code

/-- Export `"collatz_check"` as global symbol in the lowered x86-64 module. -/
@[expose] public def collatzLm : LoweredModule :=
  { collatzLmRaw with
    globals := ["collatz_check"]
    labels := collatzLmRaw.labels.map fun l =>
      if l.name == "collatz_check" then { l with isGlobal := true } else l }

/-- Relocation-free x86-64 `JitImage` produced from `collatzLm`. -/
@[expose] public def collatzJitImg : JitImage :=
  JitImage.mkChecked .x86_64 (emitText collatzLm) (collectGlobalEntries collatzLm.labels)

/-- OS-neutral `CodeImage` ready for `LeanQbe.Native.Code.load` / `Code.run`. -/
@[expose] public def collatzImage : CodeImage :=
  { arch := .x86_64
    text := collatzJitImg.text
    entries := collatzJitImg.entries.map fun e => (e.name, e.offset) }

/-- Decidable input-domain guard for register-only `collatz_check`: zero input byte buffers. -/
@[expose] public def collatzDom : NativeDom := fun ins => ins.isEmpty

/-- SysV x86-64 register ABI for calling `collatz_check(n, fuel)`. -/
@[expose] public def collatzAbi (n fuel : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm n, .imm fuel]

/-- Verified stack frame bound for `collatz_check`. -/
@[expose] public noncomputable def collatzBound : Nat := collatzCert.bound "collatz_check"

public section

theorem collatzLm_lit_check : checkLoweredLit collatzCert.code collatzLm = true := by t_kernel_rfl
theorem collatzLm_labels_check : checkLabelsMatchProg collatzCert.code collatzLm = true := by
  t_kernel_rfl
theorem collatzJitImg_ofLowered : ofLoweredAmd64 collatzLm = .ok collatzJitImg := by t_kernel_rfl
theorem collatzMod_legalSig : LegalSigAll x64LegalTarget collatzMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

private theorem collatzImage_entry_eq (e : String) :
    collatzJitImg.entry? e = collatzImage.entry? e := by
  unfold JitImage.entry? CodeImage.entry? collatzImage
  induction collatzJitImg.entries with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    cases hd.name == e <;> simp [ih]

private theorem collatzImage_entry_lt :
    ∃ off, collatzImage.entry? "collatz_check" = some off ∧ off < collatzImage.text.size :=
  ⟨0, by t_kernel_rfl, of_decide_eq_true (by t_kernel_rfl)⟩

end

/-! ## 2. Scoped Operational SysV x86-64 `NativeSem` over `Kraken.X64` -/

set_option warn.classDefReducibility false in
/-- Canonical verified `Kraken.X64.Host` for `collatzImage` mapped RX at `baseAddr`. -/
@[expose] public noncomputable def collatzHost (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + collatzJitImg.text.size < 2 ^ 64) : _root_.Host :=
  (jitImage_ofLit_refines_host collatzLm_lit_check collatzLm_labels_check
    collatzJitImg_ofLowered baseAddr hfit).choose

/-- SysV x86-64 integer argument register order (`a0..a5`). -/
@[expose] public def sysvArgRegs : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- Register-only SysV x86-64 ABI agreement for `.imm` arguments (`rdi..r9`). -/
@[expose] public def abiImmRegs (abi : NativeAbi) (s : MachineData) : Prop :=
  abi.scratch = #[] ∧
  (∀ a ∈ abi.args.toList, ∃ v, a = .imm v) ∧
  ∀ (i : Nat) (h : i < abi.args.size),
    match abi.args[i], sysvArgRegs[i]? with
    | .imm v, some r => s.regs.get64 r = v.toBitVec
    | _, _ => True

/-- Concrete angelic execution of one x86-64 `Effects` tree (dual of `Effects.All`,
compatible with nondeterministic `.undefined` choices). -/
@[expose] public def effectsMay (P : MachineState → Prop) : Effects → Prop
  | .done a => P a
  | .unimplemented _ => False
  | .gp_unaligned _ _ => False
  | .divide_error => False
  | .nonmem_load _ _ _ _ => False
  | .nonmem_store _ _ _ _ => False
  | @Effects.undefined _ _ cont => ∃ v, effectsMay P (cont v)
  | .require_read_access _ cont => effectsMay P (cont ())
  | .require_write_access _ cont => effectsMay P (cont ())
  | .require_exec_access _ cont => effectsMay P (cont ())

/-- Multi-step concrete x86-64 execution of `h.exe` stopping at return PC `ra`. -/
public inductive MayReachUntil (h : _root_.Host) (ra : Int64) (P : MachineState → Prop) :
    MachineState → Prop
  | done {st : MachineState} : st.pc = ra → P st → MayReachUntil h ra P st
  | step {st : MachineState} (mid_p : MachineState → Prop) : st.pc ≠ ra →
      effectsMay mid_p (Executable.step h.exe st .done) →
      (∀ mid, mid_p mid → MayReachUntil h ra P mid) →
      MayReachUntil h ra P st

/-- Operational return relation for `x64Sem`: there exist a valid RX load address `baseAddr`
and a conforming SysV x86-64 call state `(s, ra, R)` (with `ra` outside `h.exe`) from which a
concrete `Kraken.X64` execution `MayReachUntil` reaches `ra` with `rax = rc`. -/
@[expose] public def x64MayReturn (img : CodeImage) (entry : String) (abi : NativeAbi)
    (ins : NativeInputs) (rc : BitVec 64) : Prop :=
  img = collatzImage ∧ ins = #[] ∧
  ∃ (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + collatzJitImg.text.size < 2 ^ 64)
    (off : Nat) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
    let h := collatzHost baseAddr hfit
    img.entry? entry = some off ∧ off < img.text.size ∧
    abiImmRegs abi s ∧
    (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 ∧
    (s.dmem =⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 collatzBound) collatzBound ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) ∧
    Kraken.Executable.directivesAtAddress h.exe ra = [] ∧
    MayReachUntil h ra (fun st => st.data.regs.get64 .rax = rc)
      ⟨s, baseAddr + Int64.ofNat off⟩

/-- Domain-gated machine-level x86-64 WP over `Kraken.X64.step1` + `JitCodeLoaded M0DecodeRel`. -/
@[expose] public def x64Wp (img : CodeImage) (entry : String) (abi : NativeAbi)
    (domOk : NativeDom) (Q : NativePost) : Prop :=
  img = collatzImage ∧
  (∀ ins, domOk ins = true → ins = #[]) ∧
  abi.scratch = #[] ∧
  (∀ a ∈ abi.args.toList, ∃ v, a = .imm v) ∧
  ∀ (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + collatzJitImg.text.size < 2 ^ 64),
    let h := collatzHost baseAddr hfit
    letI : _root_.Layout := h.layout
    ∃ off : Nat,
      JitCodeLoaded M0DecodeRel collatzJitImg baseAddr h ∧
      img.entry? entry = some off ∧ off < img.text.size ∧
      ∀ (ins : NativeInputs), domOk ins = true →
      ∀ (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
        abiImmRegs abi s →
        (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
        (s.dmem =⋆
          (region (s.regs.get64 .rsp - BitVec.ofNat 64 collatzBound) collatzBound ⋆
            cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) →
        Eventually (step1 h.exe)
          (fun st =>
            st.pc = ra ∧
            (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
              st.data.regs.get64 r = s.regs.get64 r) ∧
            st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
            (st.data.dmem =⋆
              region (s.regs.get64 .rsp - BitVec.ofNat 64 collatzBound) (collatzBound + 8) ⋆ R) ∧
            Q ins (st.data.regs.get64 .rax))
          ⟨s, baseAddr + Int64.ofNat off⟩

private theorem effects_all_and_may {P Q : MachineState → Prop} :
    ∀ (eff : Effects), eff.All P → effectsMay Q eff → ∃ st, P st ∧ Q st
  | .done a, hp, hq => ⟨a, hp, hq⟩
  | .unimplemented _, hp, _ => False.elim hp
  | .gp_unaligned _ _, hp, _ => False.elim hp
  | .divide_error, hp, _ => False.elim hp
  | .nonmem_load _ _ _ _, hp, _ => False.elim hp
  | .nonmem_store _ _ _ _, hp, _ => False.elim hp
  | @Effects.undefined _ _ cont, hp, ⟨v, hq⟩ => effects_all_and_may (cont v) (hp v) hq
  | .require_read_access _ cont, hp, hq => effects_all_and_may (cont ()) hp hq
  | .require_write_access _ cont, hp, hq => effects_all_and_may (cont ()) hp hq
  | .require_exec_access _ cont, hp, hq => effects_all_and_may (cont ()) hp hq

private theorem effects_all_imp_may {P Q : MachineState → Prop} (hPQ : ∀ st, P st → Q st) :
    ∀ (eff : Effects), eff.All P → effectsMay Q eff
  | .done a, hp => hPQ a hp
  | .unimplemented _, hp => False.elim hp
  | .gp_unaligned _ _, hp => False.elim hp
  | .divide_error, hp => False.elim hp
  | .nonmem_load _ _ _ _, hp => False.elim hp
  | .nonmem_store _ _ _ _, hp => False.elim hp
  | @Effects.undefined α inst cont, hp =>
    let v := NondetSupportingType.from_hash (α := α) (t := inst) 0
    ⟨v, effects_all_imp_may hPQ (cont v) (hp v)⟩
  | .require_read_access _ cont, hp => effects_all_imp_may hPQ (cont ()) hp
  | .require_write_access _ cont, hp => effects_all_imp_may hPQ (cont ()) hp
  | .require_exec_access _ cont, hp => effects_all_imp_may hPQ (cont ()) hp

private theorem step1_at_empty {h : _root_.Host} {st : MachineState} {P : MachineState → Prop}
    (hempty : Kraken.Executable.directivesAtAddress h.exe st.pc = []) :
    @step1 h.layout h.exe st P ↔ P st := by
  letI : _root_.Layout := h.layout
  simp [step1, Executable.step, hempty, Directives.interp, Effects.All]

private theorem eventually_and_mayReach {h : _root_.Host} {ra : Int64}
    {P₁ P₂ : MachineState → Prop}
    (hra : Kraken.Executable.directivesAtAddress h.exe ra = []) :
    ∀ {st}, Eventually (@step1 h.layout h.exe) (fun st => st.pc = ra ∧ P₁ st) st →
      MayReachUntil h ra P₂ st → ∃ st', P₁ st' ∧ P₂ st' := by
  intro st hev
  induction hev with
  | done st h1 =>
    intro hr
    cases hr with
    | done _ h2 => exact ⟨st, h1.2, h2⟩
    | step _ hne _ _ => exact absurd h1.1 hne
  | step st mid_p hstep _ ih =>
    intro hr
    by_cases hpc : st.pc = ra
    · have hmid : mid_p st := (step1_at_empty (hpc ▸ hra)).mp hstep
      exact ih st hmid hr
    · cases hr with
      | done hpc' _ => exact absurd hpc' hpc
      | step mid_q _ hmay hcont =>
        obtain ⟨mid, hmid, hq⟩ := effects_all_and_may _ hstep hmay
        exact ih mid hmid (hcont mid hq)

private theorem eventually_imp_mayReach {h : _root_.Host} {ra : Int64}
    {P : MachineState → Prop}
    (hra : Kraken.Executable.directivesAtAddress h.exe ra = []) :
    ∀ {st}, Eventually (@step1 h.layout h.exe) (fun st => st.pc = ra ∧ P st) st →
      MayReachUntil h ra P st := by
  intro st hev
  induction hev with
  | done st h1 => exact .done h1.1 h1.2
  | step st mid_p hstep _ ih =>
    by_cases hpc : st.pc = ra
    · exact ih st ((step1_at_empty (hpc ▸ hra)).mp hstep)
    · exact .step mid_p hpc (effects_all_imp_may (fun _ => id) _ hstep) ih

private theorem mayReach_exists_rc {h : _root_.Host} {ra : Int64} {P : MachineState → Prop} :
    ∀ {st : MachineState}, MayReachUntil h ra P st →
      ∃ rc : BitVec 64, MayReachUntil h ra (fun st' => st'.data.regs.get64 .rax = rc) st := by
  intro st hr
  induction hr with
  | done hpc _ => exact ⟨_, .done hpc rfl⟩
  | step mid_p hne hmay _ ih =>
    have haux : ∀ (eff : Effects) (A : MachineState → Prop),
        effectsMay A eff →
        (∀ s, A s → ∃ rc, MayReachUntil h ra (fun st' => st'.data.regs.get64 .rax = rc) s) →
        ∃ rc, effectsMay (MayReachUntil h ra (fun st' => st'.data.regs.get64 .rax = rc)) eff := by
      intro eff A
      induction eff with
      | done a => intro ha hih; exact hih a ha
      | unimplemented _ | gp_unaligned _ _ | divide_error | nonmem_load _ _ _ _
      | nonmem_store _ _ _ _ => intro h; exact False.elim h
      | undefined _ ihE =>
        rintro ⟨v, hv⟩ hih
        obtain ⟨rc, hrc⟩ := ihE v hv hih
        exact ⟨rc, v, hrc⟩
      | require_read_access _ _ ihE | require_write_access _ _ ihE
      | require_exec_access _ _ ihE => intro ha hih; exact ihE () ha hih
    obtain ⟨rc, hrc⟩ := haux _ _ hmay ih
    exact ⟨rc, .step _ hne hrc (fun _ => id)⟩

private theorem collatzFit0 : (0 : Int64).toUInt64.toNat + collatzJitImg.text.size < 2 ^ 64 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem withAddresses_ne_neg1 :
    ∀ (prog : List (Kraken.Sized Directive)) (start : Nat),
      start + (prog.map (·.size)).sum < 2 ^ 64 - 1 →
      ∀ x ∈ Kraken.Executable.withAddresses { startAddr := Int64.ofNat start, program := prog },
        x.addr ≠ -1
  | [], _, _, _, hx => by simp [Kraken.Executable.withAddresses] at hx
  | hd :: tl, start, hlt, x, hx => by
    simp only [Kraken.Executable.withAddresses, List.mem_cons] at hx
    rcases hx with rfl | htl
    · intro h
      have h1 := congrArg (fun a : Int64 => a.toUInt64.toNat) h
      have hneg : (-1 : Int64).toUInt64.toNat = 2 ^ 64 - 1 := by decide
      rw [hneg] at h1
      have hst : (Int64.ofNat start).toUInt64.toNat = start := by
        show (BitVec.ofNat 64 start).toNat = start
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [hst] at h1; omega
    · have hadd : Int64.ofNat start + Int64.ofNat hd.size = Int64.ofNat (start + hd.size) := by
        apply Int64.toBitVec.inj
        simp only [Int64.toBitVec_add]
        exact (BitVec.ofNat_add start hd.size).symm
      rw [hadd] at htl
      exact withAddresses_ne_neg1 tl (start + hd.size) (by simp at hlt; omega) x htl

private theorem host_empty_ra_of_loaded {host : _root_.Host}
    (hload : JitCodeLoaded M0DecodeRel collatzJitImg 0 host) :
    Kraken.Executable.directivesAtAddress host.exe (-1) = [] := by
  let exe : Kraken.Executable Instr ConstExpr := host.exe
  have hstart : exe.startAddr = Int64.ofNat 0 := hload.layout_start
  have hlen : exe.program.length = host.prog.length := by
    change (@Kraken.Layout.apply _ _ host.layout host.prog).program.length = host.prog.length
    simp [Kraken.Layout.apply]
  have hsum : (exe.program.map (·.size)).sum = collatzJitImg.text.size := by
    have h1 : collatzJitImg.text.size = exe.sizeBefore host.prog.length := hload.refines_host.1
    rw [h1, Kraken.Executable.sizeBefore, ← hlen, List.take_length]
  have hlt : 0 + (exe.program.map (·.size)).sum < 2 ^ 64 - 1 := by
    rw [hsum]; exact of_decide_eq_true (by t_kernel_rfl)
  have hall : ∀ x ∈ exe.withAddresses, x.addr ≠ -1 := by
    have heq : exe = { startAddr := Int64.ofNat 0, program := exe.program } := by
      cases he : exe with
      | mk sa pr => simp only [he] at hstart; subst hstart; rfl
    rw [heq]
    exact withAddresses_ne_neg1 exe.program 0 hlt
  have hdrop : exe.withAddresses.dropWhile (fun x => decide (x.addr ≠ -1)) = [] := by
    revert hall
    induction exe.withAddresses with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hall'
      have hx := hall' x List.mem_cons_self
      simp only [List.dropWhile_cons, decide_eq_true hx, ↓reduceIte]
      exact ih (fun y hy => hall' y (List.mem_cons_of_mem _ hy))
  change Kraken.Executable.directivesAtAddress exe (-1) = []
  unfold Kraken.Executable.directivesAtAddress
  rw [hdrop]; rfl

private theorem collatzHost0_empty_ra :
    Kraken.Executable.directivesAtAddress (collatzHost 0 collatzFit0).exe (-1) = [] := by
  unfold collatzHost
  exact host_empty_ra_of_loaded
    (jitImage_ofLit_refines_host collatzLm_lit_check collatzLm_labels_check
      collatzJitImg_ofLowered 0 collatzFit0).choose_spec.2.2

private def mkImmReg64s (abi : NativeAbi) (rsp : BitVec 64) : Reg64s :=
  let v (i : Nat) : UInt64 := match abi.args[i]? with | some (.imm x) => x | _ => 0
  { rdi := v 0, rsi := v 1, rdx := v 2, rcx := v 3, r8 := v 4, r9 := v 5,
    rsp := UInt64.ofBitVec rsp }

private theorem mkImmReg64s_abi {abi : NativeAbi} {rsp : BitVec 64} {dmem : DataMem}
    (hscr : abi.scratch = #[]) (himm : ∀ a ∈ abi.args.toList, ∃ v, a = .imm v) :
    abiImmRegs abi { regs := mkImmReg64s abi rsp, dmem } := by
  refine ⟨hscr, himm, fun i hi => ?_⟩
  have hget : abi.args[i]? = some abi.args[i] := getElem?_pos abi.args i hi
  cases harg : abi.args[i] with
  | imm x =>
    rw [harg] at hget
    cases i with
    | zero => simp [sysvArgRegs, mkImmReg64s, Reg64s.get64, hget]
    | succ i =>
      cases i with
      | zero => simp [sysvArgRegs, mkImmReg64s, Reg64s.get64, hget]
      | succ i =>
        cases i with
        | zero => simp [sysvArgRegs, mkImmReg64s, Reg64s.get64, hget]
        | succ i =>
          cases i with
          | zero => simp [sysvArgRegs, mkImmReg64s, Reg64s.get64, hget]
          | succ i =>
            cases i with
            | zero => simp [sysvArgRegs, mkImmReg64s, Reg64s.get64, hget]
            | succ i =>
              cases i with
              | zero => simp [sysvArgRegs, mkImmReg64s, Reg64s.get64, hget]
              | succ _ => simp [sysvArgRegs]
  | ptr _ | len _ | scratchPtr _ | scratchLen _ =>
    obtain ⟨v, hv⟩ := himm abi.args[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
    rw [harg] at hv; cases hv

private theorem collatzStack_witness (abi : NativeAbi) (ra : Int64)
    (hscr : abi.scratch = #[]) (himm : ∀ a ∈ abi.args.toList, ∃ v, a = .imm v) :
    ∃ s : MachineData,
      abiImmRegs abi s ∧
      (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 ∧
      (s.dmem =⋆
        (region (s.regs.get64 .rsp - BitVec.ofNat 64 collatzBound) collatzBound ⋆
          cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ emp) := by
  have hb : collatzBound < 2 ^ 60 := of_decide_eq_true (by t_kernel_rfl)
  let rspNat : Nat := ((collatzBound / 16) + 2) * 16 - 8
  let rsp : BitVec 64 := BitVec.ofNat 64 rspNat
  let mStack : Mem 64 := (List.replicate collatzBound (0 : UInt8)).At
    (rsp - BitVec.ofNat 64 collatzBound)
  let mRa : Mem 64 := (Int.toBytes 8 ra.toBitVec.toInt).At rsp
  refine ⟨{ regs := mkImmReg64s abi rsp, dmem := mStack.union mRa },
    mkImmReg64s_abi hscr himm, ?_, ?_⟩
  · show (rsp + 8#64).toNat % 16 = 0
    have hrsp : rsp.toNat = rspNat := by
      simp only [rsp, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by dsimp only [rspNat]; omega)
    rw [BitVec.toNat_add, hrsp]; change (rspNat + 8) % 2 ^ 64 % 16 = 0
    dsimp only [rspNat]; omega
  · have hrsp : rsp.toNat = rspNat := by
      simp only [rsp, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by dsimp only [rspNat]; omega)
    have hbNat : (BitVec.ofNat 64 collatzBound).toNat = collatzBound := Nat.mod_eq_of_lt (by omega)
    have hsub : (rsp - BitVec.ofNat 64 collatzBound).toNat = rspNat - collatzBound := by
      rw [BitVec.toNat_sub, hrsp, hbNat]; dsimp only [rspNat]; omega
    have hdisj : mStack.inter mRa = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro a ha
      rw [inter_eq, mem_inter_iff] at ha
      obtain ⟨i, hi, ha1⟩ := (mem_At_iff _ _ _).mp ha.1
      obtain ⟨j, hj, ha2⟩ := (mem_At_iff _ _ _).mp ha.2
      simp only [List.length_replicate] at hi
      have hlenRa : (Int.toBytes 8 ra.toBitVec.toInt).length = 8 := Int.toBytes_length 8 _
      rw [hlenRa] at hj
      have heq := congrArg BitVec.toNat (ha1.symm.trans ha2)
      rw [BitVec.toNat_add, BitVec.toNat_add, hsub, hrsp, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        at heq
      have hlt1 : rspNat + 8 < 2 ^ 64 := by dsimp only [rspNat]; omega
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega
    rw [sep_emp, sep_iff]
    exact ⟨mStack, mRa, rfl, hdisj, ⟨List.replicate collatzBound 0, by simp, rfl⟩, rfl⟩

/-- Scoped sound operational x86-64 `NativeSem` (`wp_mono`, `wp_sound`, and `wp_total` proved
directly from `Kraken.X64.Executable.step`, `<= std3`). -/
@[expose] public noncomputable def x64Sem : NativeSem where
  arch := .x86_64
  mayReturn := x64MayReturn
  wp := x64Wp
  wp_mono := fun himpl ⟨himg, hdomE, hscr, himm, hrun⟩ =>
    ⟨himg, hdomE, hscr, himm, fun baseAddr hfit =>
      let ⟨off, hload, hent, hoff, hcall⟩ := hrun baseAddr hfit
      ⟨off, hload, hent, hoff, fun ins hdom s ra R habi hsp hmem =>
        eventually_weaken _ _ _ _
          (fun _ ⟨hpc, hcal, hrsp, hm, hq⟩ => ⟨hpc, hcal, hrsp, hm, himpl ins _ hdom hq⟩)
          (hcall ins hdom s ra R habi hsp hmem)⟩⟩
  wp_sound := by
    rintro img entry abi domOk Q ins rc ⟨himg, _, _, _, hrun⟩ hdom
      ⟨_, _, baseAddr, hfit, off, s, ra, R, hent, _, habi, hsp, hmem, hra, hreach⟩
    obtain ⟨off', _, hent', _, hcall⟩ := hrun baseAddr hfit
    rw [hent'] at hent; cases hent
    let h := collatzHost baseAddr hfit
    have hev : Eventually (@step1 h.layout h.exe)
        (fun st => st.pc = ra ∧ Q ins (st.data.regs.get64 .rax)) ⟨s, baseAddr + Int64.ofNat off⟩ :=
      eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.2.2.2⟩) (hcall ins hdom s ra R habi hsp hmem)
    obtain ⟨st', hq, hrc⟩ := eventually_and_mayReach hra hev hreach
    exact hrc ▸ hq
  wp_total := by
    rintro img entry abi domOk Q ins ⟨himg, hdomE, hscr, himm, hrun⟩ hdom
    obtain ⟨off, _, hent, hoff, hcall⟩ := hrun 0 collatzFit0
    obtain ⟨s, habi, hsp, hmem⟩ := collatzStack_witness abi (-1) hscr himm
    let h := collatzHost 0 collatzFit0
    have hev : Eventually (@step1 h.layout h.exe)
        (fun st => st.pc = -1 ∧ True) ⟨s, 0 + Int64.ofNat off⟩ :=
      eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, trivial⟩)
        (hcall ins hdom s (-1) emp habi hsp hmem)
    have hr := eventually_imp_mayReach collatzHost0_empty_ra hev
    obtain ⟨rc, hrc⟩ := mayReach_exists_rc hr
    exact ⟨rc, himg, hdomE ins hdom, 0, collatzFit0, off, s, -1, emp, hent, hoff, habi, hsp, hmem,
      collatzHost0_empty_ra, hrc⟩

/-! ## 3. End-to-End `CodeImage.Spec` & Non-Vacuity Proofs (`<= std3`) -/

public section

/-- End-to-end kernel-checked x86-64 `CodeImage.Spec` for `collatzImage`:
running `collatzImage` at `"collatz_check"` on `(n, fuel)` is memory- and ABI-safe under
`Kraken.X64.step1`, and returning `rc = 1#64` implies `collatzReachesOne fuel.toNat n.toNat`. -/
theorem collatzImage_spec (n fuel : UInt64) :
    collatzImage.Spec x64Sem collatzDom "collatz_check" (collatzAbi n fuel)
      (fun _ rc => rc = 1#64 → collatzReachesOne fuel.toNat n.toNat) := by
  have himm : ∀ a ∈ (collatzAbi n fuel).args.toList, ∃ v, a = .imm v := by
    intro a ha; simp [collatzAbi, NativeAbi.ofArgs] at ha
    rcases ha with rfl | rfl <;> exact ⟨_, rfl⟩
  refine ⟨⟨rfl, collatzImage_entry_lt, by simp [collatzAbi, NativeAbi.ofArgs,
      NativeAbi.scratchWellFormed]⟩,
    fun ins _ => by simp [collatzAbi, NativeAbi.ofArgs, NativeAbi.wellFormed],
    rfl, fun ins hdom => by simpa [collatzDom, Array.isEmpty_iff] using hdom, rfl, himm, ?_⟩
  intro baseAddr hfit
  have hspec0 := (jitImage_ofLit_refines_host collatzLm_lit_check collatzLm_labels_check
    collatzJitImg_ofLowered baseAddr hfit).choose_spec
  let h : _root_.Host := collatzHost baseAddr hfit
  have hprog : h.prog = collatzCert.code := hspec0.1
  have hload : JitCodeLoaded M0DecodeRel collatzJitImg baseAddr h := hspec0.2.2
  have hc : collatzCert.code.IsInfixAt (x64Target.mach.prog h) 0 := by
    change collatzCert.code.IsInfixAt h.prog 0; rw [hprog]; exact List.prefix_refl _
  have hfn := (collatzCert.fnSpec h collatzEnv 0 hc
    (fun i j l hi hj => hload.labels_unique i j l hi hj)
    collatzMod_acyclic collatzMod_wf collatzMod_wp
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) List.mem_cons_self).2
  have ⟨has, hrs⟩ := collatzMod_legalSig collatzFn List.mem_cons_self
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
    (List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self))
    (collatzEnv_noExit collatzFn List.mem_cons_self) hfn
  have hcov := (ofLoweredAmd64_spec collatzLm collatzJitImg collatzJitImg_ofLowered).2.2.2.2.2.2.2.2
  obtain ⟨off, hent, _⟩ := hcov "collatz_check" (by decide)
  obtain ⟨hlbl, _⟩ := hload.entry_label_eq hent
  have hentImg : collatzImage.entry? "collatz_check" = some off := by
    rw [← collatzImage_entry_eq]; exact hent
  have hoffLt : off < collatzImage.text.size := by
    obtain ⟨_, h0, hlt⟩ := collatzImage_entry_lt
    rw [hentImg] at h0; cases h0; exact hlt
  refine ⟨off, hload, hentImg, hoffLt, fun ins _ s ra R habi hsp hmem => ?_⟩
  have hrdi : s.regs.get64 .rdi = n.toBitVec := habi.2.2 0 (by simp [collatzAbi, NativeAbi.ofArgs])
  have hrsi : s.regs.get64 .rsi = fuel.toBitVec :=
    habi.2.2 1 (by simp [collatzAbi, NativeAbi.ofArgs])
  have hargs : x64Target.ArgsIn (as := [i64, i64]) (n.toBitVec, fuel.toBitVec, ()) s :=
    ⟨_, rfl, .cons ⟨by decide, by simpa using hrdi⟩ (.cons ⟨by decide, by simpa using hrsi⟩ .nil)⟩
  have hmem0 : s.dmem =⋆ Eq (∅ : Mem 64) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 collatzBound) collatzBound ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R := by
    rw [eq_empty_eq_emp, emp_sep]; exact hmem
  have hspec : collatzEnv collatzFn.name collatzFn.as collatzFn.rs
      (n.toBitVec, fuel.toBitVec, ()) ∅
      (fun (r, ()) m' => m' = ∅ ∧ (r = 1#64 → collatzReachesOne fuel.toNat n.toNat))
      (fun _ _ _ _ => False) :=
    fun r _ hreach => ⟨rfl, fun hr1 => by simpa [UInt64.toNat_toBitVec] using hreach hr1⟩
  letI : _root_.Host := h
  have hev := x64_of_returns (hh := h) hsrc hspec s ra R hargs hsp hmem0
  dsimp only [collatzFn] at hev
  rw [hlbl] at hev
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st ⟨hpc, hcal, hrsp, ⟨r, ⟨⟩⟩, m', ⟨rfl, hreach⟩, hrets, hmem'⟩
  have hrax : st.data.regs.get64 .rax = r := x64Init.retsIn_singleton r st.data hrets
  have hmem'' : st.data.dmem =⋆
      region (s.regs.get64 .rsp - BitVec.ofNat 64 collatzBound) (collatzBound + 8) ⋆ R := by
    rwa [eq_empty_eq_emp, emp_sep] at hmem'
  exact ⟨hpc, hcal, hrsp, hmem'', hrax ▸ hreach⟩

/-- `VerifiedProc` packaging `collatzImage`, `collatzDom`, and `collatzImage_spec`. -/
@[expose] noncomputable def collatzProc (n fuel : UInt64) : VerifiedProc where
  sem := x64Sem
  image := collatzImage
  domOk := collatzDom
  entry := "collatz_check"
  abi := collatzAbi n fuel
  post := fun _ rc => rc = 1#64 → collatzReachesOne fuel.toNat n.toNat
  sound := collatzImage_spec n fuel

/-- Non-vacuity witness (`collatzDom #[] = true`): `collatzImage_spec` cannot prove `False`. -/
theorem collatz_nonvacuous (n fuel : UInt64) :
    ¬ collatzImage.Spec x64Sem collatzDom "collatz_check" (collatzAbi n fuel) (fun _ _ => False) :=
  CodeImage.domOk_not_spec_false (ins := #[]) rfl

/-- `VerifiedProc.NonVacuous` witness for `collatzProc`: every `(n, fuel)` has a run. -/
theorem collatzProc_nonVacuous (n fuel : UInt64) : (collatzProc n fuel).NonVacuous :=
  (collatzProc n fuel).nonVacuous_of_domOk (ins := #[]) rfl

/-- Concrete pure witness: `n = 1` reaches `1` in `1` step (`collatzReachesOne 1 1`). -/
theorem collatz_one_reaches_one : collatzReachesOne 1 1 := rfl

end

end LeanQbe.T.Amd64.CollatzNative
