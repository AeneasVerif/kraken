module

public import LeanQbe.T.Notation
public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Examples.BenchmarkCertKit
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas

/-!
# Trio #2: Assembly-Level WP-Guarded Native Interface (`CollatzAsmDemo`)

Compare-and-contrast example at the **x86-64 Assembly (`Program := List Directive`)** boundary:
- **Verified (outside TCB):** `collatz_check` IR soundness (`collatz_check_wp`) + LeanQbe's x86-64
  compiler (`compileChecked`) to `collatzAsmProg`; **ZERO** verified assembler (`Amd64.Asm.*`).
- **In TCB (unlike Trio #1):** assembly printer, host assembler (`as`/`objcopy`), `LeanQbeNative`.
- **Soundness & Nondeterminism (P0.3):** `AsmProgram.ObservedReturn` is defined via operational
  `AsmSem.mayReturn` (NEVER impredicative `∀ Q, Spec Q → Q`), with `wp_sound`, per-input
  `wp_total` (on `ins.length = abi.arity`), and domain-gated `post_of_observed`. Observing one
  run proves `rc` is *a possible* outcome — NEVER uniqueness (`observedReturn_nondet_compat`)!
-/

set_option autoImplicit false
public section
namespace LeanQbe.T.Amd64.CollatzAsmDemo
open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Notation LeanQbe.T.BenchmarkCertKit LeanQbe.T.Amd64
open Kraken
/-! ## 1. Collatz Spec, Pure-Register IR (`collatz_check`), and Direct WP Proof -/

@[expose] def collatzStep (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1
@[expose] def collatzReachesOne : Nat → Nat → Prop
  | 0, n => n = 1
  | fuel + 1, n => n = 1 ∨ collatzReachesOne fuel (collatzStep n)

/-- Pure-register `collatz_check(n, fuel) -> i64` with explicit `u64` overflow guard
`n > (2^64 - 2) / 3 = 6148914691236517204` (`0` C0/`FrameCalc`, `0` heap memory). -/
@[expose] def collatzCheckFn : Fn := tqbe $collatz_check(%n:l, %fuel:l) -> l {
  loop @lp(%x:l = %n, %f:l = %fuel) {
    %is1 =b ceql %x, 1
    jnz %is1, { ret 1 }, {
      %done =b ceql %f, 0
      jnz %done, { ret 0 }, {
        %f' =l sub %f, 1
        %odd =l and %x, 1
        %isEven =b ceql %odd, 0
        jnz %isEven, {
          %half =l shr %x, 1
          continue @lp(%half, %f')
        }, {
          %ovf =b cugtl %x, 6148914691236517204
          jnz %ovf, { ret 0 }, {
            %t =l mul %x, 3
            %next =l add %t, 1
            continue @lp(%next, %f')
          } } } } } }

@[expose] def collatzContract : Spec [i64, i64] [i64] := fun (n, fuel, ()) m Q _ =>
  ∀ rc : BitVec 64, (rc = 1#64 → collatzReachesOne fuel.toNat n.toNat) → Q (rc, ()) m
@[expose] def collatzEnv : Env
  | "collatz_check", [.bits 64, .bits 64], [.bits 64] => collatzContract
  | _, _, _ => fun _ _ _ _ => False

theorem collatz_check_wp (Γ : Env) :
    ∀ args m Q X, collatzContract args m Q X → Func.wp Γ collatzCheckFn.body args m Q X := by
  rintro ⟨n, fuel, ⟨⟩⟩ m Q X hQ; dsimp only [Func.wp, collatzCheckFn]
  refine wp_loop_group (fun k xs m' => m' = m ∧ xs.2.1.toNat = k ∧
      (collatzReachesOne k xs.1.toNat → collatzReachesOne fuel.toNat n.toNat))
    (fun J k ⟨x, f, ⟨⟩⟩ m' hback ⟨hm, hfk, himpl⟩ => ?_)
    (fun J hJ => by wp_unfold; exact hJ fuel.toNat (n, fuel, ()) m ⟨rfl, rfl, id⟩)
  subst m'; dsimp only [Blocks.get_here] at *; wp_unfold
  refine ⟨fun hx1 => hQ 1#64 fun _ => himpl ?_, fun _ =>
    ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hf0 => ?_⟩⟩
  · have hx : x.toNat = 1 := congrArg BitVec.toNat hx1; cases k <;> simp [collatzReachesOne, hx]
  · cases hf : f.toNat with
    | zero => exact absurd (BitVec.eq_of_toNat_eq hf) hf0
    | succ k' =>
      have hk : k = k' + 1 := hfk.symm.trans hf
      have hsub : (f - 1#64).toNat = k' := by have := f.isLt; simp [BitVec.toNat_sub]; omega
      refine ⟨fun heven => ?_, fun hodd => ⟨fun _ => hQ 0#64 (fun h => by cases h), fun hno => ?_⟩⟩
      · have hshr : (x >>> 1).toNat = collatzStep x.toNat := by
          have hmod : x.toNat % 2 = 0 := by
            simpa [BitVec.toNat_and, Nat.and_one_is_mod] using congrArg BitVec.toNat heven
          simp [collatzStep, hmod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact hback k' (x >>> 1, f - 1#64, ()) m (by omega)
          ⟨rfl, hsub, fun h => himpl (hk ▸ Or.inr (hshr ▸ h))⟩
      · have hstep : (x * 3#64 + 1#64).toNat = collatzStep x.toNat := by
          have hmod : x.toNat % 2 = 1 := by
            have h1 : (x &&& 1#64).toNat ≠ 0 :=
              fun hz => hodd (BitVec.eq_of_toNat_eq (by simpa using hz))
            simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
              Nat.and_one_is_mod] at h1; omega
          have hle : x.toNat ≤ 6148914691236517204 := by
            simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hno; exact hno
          simp only [collatzStep, hmod, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.reducePow, Nat.reduceMod, Nat.one_ne_zero, ↓reduceIte]; omega
        exact hback k' (x * 3#64 + 1#64, f - 1#64, ()) m (by omega)
          ⟨rfl, hsub, fun h => himpl (hk ▸ Or.inr (hstep ▸ h))⟩

/-! ## 2. Verified x86-64 Compilation Stopping at `Program` (`List Directive`) -/

@[expose] def mkTrie {α : Type} (xs : List (Nat × α)) : Trie α :=
  xs.foldl (fun t (k, v) => t.insert k v) .empty
@[expose] def collatzHints : List x64Target.toIsa.Hints := [{
  dest := mkTrie [(2, .flag .z), (5, .flag .z), (6, .gpr .rsi), (8, .flag .z), (9, .flag .nc),
    (10, .gpr .rdi), (11, .gpr .rdi), (12, .flag .z), (13, .gpr .rdi), (14, .flag .z)],
  entry := mkTrie [(0, { live := [], ploc := [.gpr .rax], liveZ := [], plocZ := [false] }),
    (1, { live := [], ploc := [.gpr .rdi, .gpr .rsi], liveZ := [], plocZ := [false, false] })],
  elide := mkTrie [(7, true)],
  deferJnz := mkTrie [(0, true), (4, true), (8, true), (10, true), (14, true), (20, true)] }]
theorem collatz_compile_check : checkCompile x64Target x64Layout x64LegalTarget [] [] 0
    [collatzCheckFn] collatzHints 2048 = true := by t_kernel_rfl
@[expose] def collatzCompiled :
    Compiled x64Target x64LegalTarget [] [] 0 [collatzCheckFn] collatzHints 2048 :=
  compileChecked x64Target x64Layout x64LegalTarget x64LabelClean
    [] [] 0 [collatzCheckFn] collatzHints 2048 collatz_compile_check

/-! ## 3. Assembly-Level WP-Guarded Interface (`AsmProgram`, Operational `mayReturn`) -/

structure SysVRegAbi where arity : Nat deriving Repr, BEq, DecidableEq
structure AsmProgram where
  code : Program
  stackBound : Nat := 0
structure AsmSem where
  wp : AsmProgram → String → SysVRegAbi → (List (BitVec 64) → BitVec 64 → Prop) → Prop
  mayReturn : AsmProgram → String → SysVRegAbi → List (BitVec 64) → BitVec 64 → Prop
  wp_mono : ∀ {p e a P Q},
    (∀ ins rc, ins.length = a.arity → P ins rc → Q ins rc) → wp p e a P → wp p e a Q
  wp_sound : ∀ {p e a Q ins rc},
    wp p e a Q → ins.length = a.arity → mayReturn p e a ins rc → Q ins rc
  wp_total : ∀ {p e a Q ins}, wp p e a Q → ins.length = a.arity → ∃ rc, mayReturn p e a ins rc

@[expose] def AsmProgram.Spec (p : AsmProgram) (sem : AsmSem) (e : String) (a : SysVRegAbi)
    (Q : List (BitVec 64) → BitVec 64 → Prop) : Prop := sem.wp p e a Q
/-- Non-unique operational observation (`sem.mayReturn`, NEVER impredicative `∀ Q, Spec Q → Q`). -/
@[expose] def AsmProgram.ObservedReturn (p : AsmProgram) (sem : AsmSem) (e : String)
    (a : SysVRegAbi) (ins : List (BitVec 64)) (rc : BitVec 64) : Prop := sem.mayReturn p e a ins rc
theorem AsmProgram.post_of_observed {p : AsmProgram} {sem : AsmSem} {e : String} {a : SysVRegAbi}
    {Q : List (BitVec 64) → BitVec 64 → Prop} {ins : List (BitVec 64)} {rc : BitVec 64}
    (h : p.Spec sem e a Q) (hdom : ins.length = a.arity)
    (obs : p.ObservedReturn sem e a ins rc) : Q ins rc := sem.wp_sound h hdom obs
theorem AsmProgram.consistent_of_spec {p : AsmProgram} {sem : AsmSem} {e : String} {a : SysVRegAbi}
    {ins : List (BitVec 64)} (hdom : ins.length = a.arity) :
    ¬ p.Spec sem e a (fun ins' _ => ins' ≠ ins) := fun h =>
  let ⟨_, hr⟩ := sem.wp_total h hdom; sem.wp_sound h hdom hr rfl

@[expose] def sysVArgReg : Nat → Reg64
  | 0 => .rdi | 1 => .rsi | 2 => .rdx | 3 => .rcx | 4 => .r8 | _ => .r9
@[expose] def sysVArgsIn (ins : List (BitVec 64)) (s : MachineData) : Prop :=
  ∀ i (h : i < ins.length), s.regs.get64 (sysVArgReg i) = ins[i]

/-- Angelic single-step resolution of `Kraken.X64.Effects` (dual to demonic `Effects.All`). -/
inductive EffectsMayStep : Effects → MachineState → Prop
  | done (a : MachineState) : EffectsMayStep (.done a) a
  | undefined {α : Type} [NondetSupportingType α] {cont : α → Effects} {s'} (v : α) :
      EffectsMayStep (cont v) s' → EffectsMayStep (.undefined cont) s'
  | read {sp cont s'} :
      EffectsMayStep (cont ()) s' → EffectsMayStep (.require_read_access sp cont) s'
  | write {sp cont s'} :
      EffectsMayStep (cont ()) s' → EffectsMayStep (.require_write_access sp cont) s'
  | exec {sp cont s'} :
      EffectsMayStep (cont ()) s' → EffectsMayStep (.require_exec_access sp cont) s'

/-- Operational assembly trace from `s` to first arrival at return address `ra`. -/
inductive MayReachRet [Layout] (exe : Executable) (ra : Int64) : MachineState → MachineState → Prop
  | done {s} : s.pc = ra → MayReachRet exe ra s s
  | step {s s' t} : s.pc ≠ ra → EffectsMayStep (Executable.step exe s .done) s' →
      MayReachRet exe ra s' t → MayReachRet exe ra s t

/-- Layout-polymorphic `Kraken.X64` assembly WP (`Eventually (step1 Host.exe)`): requires an
inhabited host layout with a stuttering return address `ra` plus safety, SysV ABI, and `Q` over
EVERY valid `Host` layout containing `p.code` with unique labels. -/
@[expose] def x64AsmWp (p : AsmProgram) (entry : String) (abi : SysVRegAbi)
    (Q : List (BitVec 64) → BitVec 64 → Prop) : Prop :=
  abi.arity ≤ 6 ∧ p.stackBound ≤ 2048 ∧
  (∃ (hh : Host) (k₀ : Nat), letI : Host := hh
    p.code.IsInfixAt Host.prog k₀ ∧ Host.LabelsUnique ∧
    ∃ ra : Int64, ∀ st, st.pc = ra → Executable.step Host.exe st .done = .done st) ∧
  ∀ [hh : Host] (k₀ : Nat), p.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
    x64Target.Defined hh entry ∧
    ∀ (ins : List (BitVec 64)) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
      ins.length = abi.arity → sysVArgsIn ins s → (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
      (s.dmem =⋆ (region (s.regs.get64 .rsp - BitVec.ofNat 64 p.stackBound) p.stackBound ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) →
      Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ Q ins (st.data.regs.get64 .rax) ∧
        (st.data.dmem =⋆ region (s.regs.get64 .rsp - BitVec.ofNat 64 p.stackBound)
          (p.stackBound + 8) ⋆ R))
        ⟨s, Labels.label entry⟩

/-- Operational `Kraken.X64` `mayReturn`: valid `Host`, SysV initial state carrying `ins`, and
`MayReachRet` trace returning `rc` in `rax` at a stuttering return address `ra`. -/
@[expose] def x64AsmMayReturn (p : AsmProgram) (entry : String) (abi : SysVRegAbi)
    (ins : List (BitVec 64)) (rc : BitVec 64) : Prop :=
  ∃ (hh : Host) (k₀ : Nat), letI : Host := hh
    p.code.IsInfixAt Host.prog k₀ ∧ Host.LabelsUnique ∧
    ∃ (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (t : MachineState),
      ins.length = abi.arity ∧ sysVArgsIn ins s ∧ (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 ∧
      (s.dmem =⋆ (region (s.regs.get64 .rsp - BitVec.ofNat 64 p.stackBound) p.stackBound ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) ∧
      (∀ st, st.pc = ra → Executable.step Host.exe st .done = .done st) ∧
      MayReachRet Host.exe ra ⟨s, Labels.label entry⟩ t ∧ t.data.regs.get64 .rax = rc

private theorem mayStep_sound {P : MachineState → Prop} {e : Effects} {s' : MachineState}
    (h : e.All P) (hm : EffectsMayStep e s') : P s' := by
  induction hm with
  | done _ => exact h | undefined v _ ih => exact ih (h v)
  | read _ ih | write _ ih | exec _ ih => exact ih h

private theorem all_exists_mayStep {P : MachineState → Prop} {e : Effects} (h : e.All P) :
    ∃ s', EffectsMayStep e s' ∧ P s' := by
  induction e with
  | done a => exact ⟨a, .done a, h⟩
  | @undefined _ inst _ ih =>
    rcases ih (@NondetSupportingType.from_hash _ inst 0) (h _) with ⟨s', hm, hp⟩
    exact ⟨s', .undefined _ hm, hp⟩
  | require_read_access _ _ ih => rcases ih () h with ⟨s', hm, hp⟩; exact ⟨s', .read hm, hp⟩
  | require_write_access _ _ ih => rcases ih () h with ⟨s', hm, hp⟩; exact ⟨s', .write hm, hp⟩
  | require_exec_access _ _ ih => rcases ih () h with ⟨s', hm, hp⟩; exact ⟨s', .exec hm, hp⟩
  | _ => exact h.elim

private theorem mayReachRet_sound [Layout] {exe : Executable} {ra : Int64}
    {P : MachineState → Prop} {s t : MachineState}
    (hstut : ∀ st, st.pc = ra → Executable.step exe st .done = .done st)
    (hev : Eventually (step1 exe) (fun st => st.pc = ra ∧ P st) s)
    (hr : MayReachRet exe ra s t) : P t := by
  induction hev with
  | done _ hp => cases hr with | done _ => exact hp.2 | step hne _ _ => exact (hne hp.1).elim
  | step _ mid_p hs _ ih =>
    cases hr with
    | done hpc =>
      have hm : mid_p t := by unfold step1 at hs; rw [hstut t hpc] at hs; exact hs
      exact ih t hm (.done hpc)
    | step _ hms hr' => exact ih _ (mayStep_sound hs hms) hr'

private theorem mayReachRet_total [Layout] {exe : Executable} {ra : Int64}
    {P : MachineState → Prop} {s : MachineState}
    (hstut : ∀ st, st.pc = ra → Executable.step exe st .done = .done st)
    (hev : Eventually (step1 exe) (fun st => st.pc = ra ∧ P st) s) :
    ∃ t, MayReachRet exe ra s t ∧ P t := by
  induction hev with
  | done st hp => exact ⟨st, .done hp.1, hp.2⟩
  | step st mid_p hs _ ih =>
    by_cases hpc : st.pc = ra
    · have hm : mid_p st := by unfold step1 at hs; rw [hstut st hpc] at hs; exact hs
      rcases ih st hm with ⟨t, hr, hp⟩
      cases hr with | done _ => exact ⟨st, .done hpc, hp⟩ | step hne _ _ => exact (hne hpc).elim
    · rcases all_exists_mayStep hs with ⟨s', hms, hmid⟩
      rcases ih s' hmid with ⟨t, hr, hp⟩
      exact ⟨t, .step hpc hms hr, hp⟩

private def mkSysVInit (b : Nat) (ra : Int64) (ins : List (BitVec 64)) : MachineData where
  regs := {
    rdi := UInt64.ofBitVec (ins.getD 0 0), rsi := UInt64.ofBitVec (ins.getD 1 0),
    rdx := UInt64.ofBitVec (ins.getD 2 0), rcx := UInt64.ofBitVec (ins.getD 3 0),
    r8 := UInt64.ofBitVec (ins.getD 4 0), r9 := UInt64.ofBitVec (ins.getD 5 0), rsp := 0x0ff8 }
  zmms := {}
  dmem := x64InitMem b ra []

@[expose] def x64AsmSem : AsmSem where
  wp := x64AsmWp
  mayReturn := x64AsmMayReturn
  wp_mono himpl := fun ⟨ha, hb, hex, h⟩ => ⟨ha, hb, hex, fun k₀ hc hu =>
    let ⟨hdef, hrun⟩ := h k₀ hc hu
    ⟨hdef, fun ins s ra R hl hargs hsp hmem => eventually_weaken _ _ _ _
      (fun _ ⟨hpc, hcs, hsp', hq, hm⟩ => ⟨hpc, hcs, hsp', himpl ins _ hl hq, hm⟩)
      (hrun ins s ra R hl hargs hsp hmem)⟩⟩
  wp_sound hwp _ := by
    rintro ⟨hh, k₀, hc, hu, s, ra, R, t, hl, hargs, hsp, hmem, hstut, hreach, rfl⟩
    letI : Host := hh
    have hev := (hwp.2.2.2 k₀ hc hu).2 _ s ra R hl hargs hsp hmem
    exact mayReachRet_sound hstut (eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.2.2.1⟩) hev)
      hreach
  wp_total {p entry abi Q ins} hwp hl := by
    rcases hwp with ⟨ha, hb, ⟨hh, k₀, hinf, hu, ra, hstut⟩, hall⟩
    letI : Host := hh; let s0 := mkSysVInit p.stackBound ra ins
    have hargs : sysVArgsIn ins s0 := fun i hi => by
      have : i < 6 := by omega
      rcases i with _ | _ | _ | _ | _ | _ | i <;>
        first | omega |
          simp [s0, mkSysVInit, sysVArgReg, Reg64s.get64, List.getD_eq_getElem?_getD, hi]
    have hsp0 : (s0.regs.get64 .rsp + 8#64).toNat % 16 = 0 := by
      change (0x0ff8#64 + 8#64).toNat % 16 = 0; decide
    have hmem0 := x64InitMem_entry p.stackBound ra [] hb (by decide)
    rw [list_At_nil_eq_empty, eq_empty_eq_emp, emp_sep] at hmem0
    have hev := (hall k₀ hinf hu).2 ins s0 ra emp hl hargs hsp0 hmem0
    rcases mayReachRet_total hstut (eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.2.2.1⟩) hev)
      with ⟨t, hr, _⟩
    exact ⟨t.data.regs.get64 .rax, hh, k₀, hinf, hu,
      s0, ra, emp, t, hl, hargs, hsp0, hmem0, hstut, hr, rfl⟩

/-! ## 4. Certified `collatzAsmProg`, Per-Input Consistency, and Nondeterminism Compatibility -/

@[expose] def collatzAsmProg : AsmProgram :=
  ⟨collatzCompiled.code, collatzCompiled.bound "collatz_check"⟩
@[expose] def collatzPost (ins : List (BitVec 64)) (rc : BitVec 64) : Prop :=
  match ins with | [n, fuel] => rc = 1#64 → collatzReachesOne fuel.toNat n.toNat | _ => True

private theorem withAddr_ne_zero (s : Nat) (ds : List (Kraken.Sized Directive))
    (h1 : 0 < s) (h2 : s + (ds.map (·.size)).sum < 2 ^ 64) :
    ∀ x ∈ Executable.withAddresses ⟨Int64.ofNat s, ds⟩, x.addr ≠ 0 := by
  induction ds generalizing s with
  | nil => intro _ hx; simp [Executable.withAddresses] at hx
  | cons d ds ih =>
    intro x hx; simp only [Executable.withAddresses, List.mem_cons] at hx
    simp only [List.map_cons, List.sum_cons] at h2
    rcases hx with rfl | hx
    · intro h0; have := congrArg (·.toBitVec.toNat) h0; simp at this; omega
    · have heq : Int64.ofNat s + Int64.ofNat d.size = Int64.ofNat (s + d.size) := by
        apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp
      rw [heq] at hx; exact ih (s + d.size) (by omega) (by omega) x hx

private theorem collatzHost_stut_zero :
    letI : Host := collatzCompiled.host
    ∀ st, st.pc = 0 → Executable.step Host.exe st .done = .done st := by
  letI : Host := collatzCompiled.host
  have hsz : 0x1000 + ((Kraken.Executable.program Host.exe).map (·.size)).sum < 2 ^ 64 :=
    of_decide_eq_true (by t_kernel_rfl)
  have hne : ∀ x ∈ Executable.withAddresses Host.exe, x.addr ≠ 0 :=
    withAddr_ne_zero 0x1000 (Kraken.Executable.program Host.exe) (by decide) hsz
  have hdw : Kraken.Executable.directivesAtAddress Host.exe 0 = [] := by
    have hnil : ∀ {α : Type} {p : α → Bool} {xs : List α},
        (∀ x ∈ xs, p x = true) → xs.dropWhile p = [] := by
      intro α p xs h; induction xs with
      | nil => rfl
      | cons x xs ih => simp [h x List.mem_cons_self, ih (fun y hy => h y (.tail _ hy))]
    simp only [Kraken.Executable.directivesAtAddress]
    rw [hnil (fun x hx => by simp [hne x hx])]; rfl
  intro st hpc; cases st with | mk d pc =>
    dsimp only at hpc; subst hpc; simp only [Executable.step, hdw, Directives.interp]

theorem collatzAsm_spec : collatzAsmProg.Spec x64AsmSem "collatz_check" ⟨2⟩ collatzPost := by
  refine ⟨by decide, collatzCompiled.bound_le_max "collatz_check",
    ⟨collatzCompiled.host, 0, collatzCompiled.code_infix_host, collatzCompiled.labelsUnique,
      0, collatzHost_stut_zero⟩, fun {hh} k₀ hc hu => ?_⟩
  obtain ⟨hdef, hfn⟩ := single_fnspec_gen collatzCompiled hh collatzEnv (by t_kernel_rfl)
    (by t_wf_reify) (by t_kernel_rfl) (collatz_check_wp collatzEnv) k₀ hc hu rfl rfl
    (fun _ _ _ _ _ h => h)
  refine ⟨hdef, fun ins s ra R hl hargs hsp hmem => ?_⟩
  rcases ins with _ | ⟨n, _ | ⟨fuel, _ | _⟩⟩ <;> simp at hl
  have hret := x64_of_returns_emp hfn (args := (n, fuel, ()))
    (Q' := fun r => r.1 = 1#64 → collatzReachesOne fuel.toNat n.toNat)
    (fun rc hrc => ⟨hrc, emp_iff.mpr rfl⟩) s ra R
    (x64BenchAbi.argsIn_2 (hargs 0 (by simp)) (hargs 1 (by simp))) hsp hmem
  refine eventually_weaken _ _ _ _ ?_ hret
  rintro st ⟨hpc, hcs, hsp', ⟨rc, ⟨⟩⟩, hrets, hq, hm'⟩
  have hrax : st.data.regs.get64 .rax = rc := x64Init.retsIn_singleton rc st.data hrets
  exact ⟨hpc, hcs, hsp', hrax ▸ hq, hm'⟩

/-- Per-input consistency: for every length-2 `ins`, `collatzAsmProg` cannot satisfy a vacuous
spec excluding `ins` (and `x64AsmSem.wp_total collatzAsm_spec hdom` witnesses a valid return). -/
theorem collatzAsm_nonvacuous (ins : List (BitVec 64)) (hdom : ins.length = 2) :
    ¬ collatzAsmProg.Spec x64AsmSem "collatz_check" ⟨2⟩ (fun ins' _ => ins' ≠ ins) :=
  collatzAsmProg.consistent_of_spec hdom

/-- 2-outcome demonic assembly semantics (`mayReturn := rc = 0#64 ∨ rc = 1#64`). -/
@[expose] def nondetBitAsmSem : AsmSem where
  wp _ _ a Q := ∀ (ins : List (BitVec 64)), ins.length = a.arity → Q ins 0#64 ∧ Q ins 1#64
  mayReturn _ _ _ _ rc := rc = 0#64 ∨ rc = 1#64
  wp_mono := fun himpl h ins hl =>
    ⟨himpl ins 0#64 hl (h ins hl).1, himpl ins 1#64 hl (h ins hl).2⟩
  wp_sound := fun h hl hr => by rcases hr with rfl | rfl; exact (h _ hl).1; exact (h _ hl).2
  wp_total := fun _ _ => ⟨0#64, .inl rfl⟩

/-- Nondeterminism compatibility: `0#64` and `1#64` are simultaneously valid `ObservedReturn`s
(observing one NEVER implies uniqueness), yet `post_of_observed` transfers every `wp`-proved `Q`. -/
theorem observedReturn_nondet_compat (p : AsmProgram) (e : String) (a : SysVRegAbi)
    (ins : List (BitVec 64)) (hdom : ins.length = a.arity) :
    p.ObservedReturn nondetBitAsmSem e a ins 0#64 ∧ p.ObservedReturn nondetBitAsmSem e a ins 1#64 ∧
    (∀ Q, p.Spec nondetBitAsmSem e a Q → Q ins 0#64 ∧ Q ins 1#64) :=
  ⟨.inl rfl, .inr rfl, fun _ h =>
    ⟨p.post_of_observed h hdom (.inl rfl), p.post_of_observed h hdom (.inr rfl)⟩⟩
end LeanQbe.T.Amd64.CollatzAsmDemo
