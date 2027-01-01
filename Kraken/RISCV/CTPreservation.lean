module

public import Kraken.RISCV.CTCore

/-!
# Constant-Time RISC-V Determinism, Preservation & Noninterference (`Kraken.RISCV.CTPreservation`)

Determinism of `Kraken.RISCV` semantics, next-PC adequacy
(`Operation.leakEvents_determines_nextPc`), directive-level constant-time omnisemantics
(`stepCT`, `stepCTDelta`, `stepRelCT`, `StepsCT`, `stepCTRun`), trace erasure, shift invariance,
profile projection, configuration/label/fragment monotonicity, symbolic stepping (`stepCT_at`),
and absorbing-exit noninterference (`HasPubLeakAt`, `IsConstantTimeAt`,
`noninterference_operational_total`).
-/

set_option autoImplicit false

public section

namespace Kraken.RISCV.CT

open Kraken (Labels Layout WellFormedLayout)

/-! ## 1. Determinism of `Kraken.RISCV` Semantics & Next-PC Adequacy -/

/-- Monotonicity of `Kraken.Effects.All` (shared across `CT` and `CTByteSem`). -/
theorem effects_all_mono {Data : Type} {addrW : Nat}
    {P Q : Kraken.MachineState Data → Prop} (hPQ : ∀ st, P st → Q st) :
    ∀ (eff : Kraken.Effects Data addrW), eff.All P → eff.All Q
  | .done _, h => hPQ _ h
  | .unimplemented _, h | .gp_unaligned .., h | .divide_error, h | .unaligned_sp _, h
  | .nonmem_load .., h | .nonmem_store .., h | .nonmem_rmw .., h => h.elim
  | @Kraken.Effects.undefined _ _ _ _ cont, h => fun v => effects_all_mono hPQ (cont v) (h v)
  | .require_read_access _ ok, h | .require_write_access _ ok, h
  | .require_exec_access _ ok, h => effects_all_mono hPQ (ok ()) h

/-- Pure total, `Std.Format`-free deterministic evaluator for `Kraken.Effects`: returns `some s`
iff the deterministic effect tree terminates cleanly at `s`, and `none` on any trap or `undefined`
branch (avoids `Effects.run`'s `Std.Format.be` partial dependency for strict `audit_axioms`). -/
@[expose] def effectsEval? {Data : Type} {addrW : Nat} :
    Kraken.Effects Data addrW → Option (Kraken.MachineState Data)
  | .done s => some s
  | .unimplemented _ | .gp_unaligned _ _ | .divide_error | .unaligned_sp _
  | .nonmem_load _ _ _ _ | .nonmem_store _ _ _ _ | .nonmem_rmw _ _ _ _ _
  | @Kraken.Effects.undefined _ _ _ _ _ => none
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    effectsEval? (ok ())

/-- For any deterministic `Effects` tree (`eff.deterministic = true`), `eff.All P` is logically
equivalent to `∃ st', effectsEval? eff = some st' ∧ P st'`. -/
theorem effects_all_iff_eval_of_deterministic {Data : Type} {addrW : Nat}
    (eff : Kraken.Effects Data addrW) (hdet : eff.deterministic = true)
    (P : Kraken.MachineState Data → Prop) :
    eff.All P ↔ ∃ st', effectsEval? eff = some st' ∧ P st' := by
  induction eff with
  | done a =>
    constructor
    · intro hp; exact ⟨a, rfl, hp⟩
    · rintro ⟨st', heq, hp⟩; injection heq with ha; exact ha ▸ hp
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ =>
    exact ⟨fun hf => hf.elim, fun ⟨_, heq, _⟩ => nomatch heq⟩
  | undefined _ _ => cases hdet
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () hdet

/-- Agreement between pure `effectsEval?` and `Effects.run` on deterministic `Effects` trees. -/
theorem effectsEval?_iff_run_of_deterministic {Data : Type} {addrW : Nat}
    (eff : Kraken.Effects Data addrW) (hdet : eff.deterministic = true)
    (h : UInt64) (st' : Kraken.MachineState Data) :
    effectsEval? eff = some st' ↔ eff.run h = .ok st' := by
  induction eff with
  | done a =>
    constructor
    · intro heq; injection heq with ha; exact congrArg Except.ok ha
    · intro hr; injection hr with ha; exact congrArg some ha
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ =>
    exact ⟨(fun heq => nomatch heq), (fun hr => nomatch hr)⟩
  | undefined _ _ => cases hdet
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () hdet

/-- For any deterministic `Effects` tree (`eff.deterministic = true`), `eff.All P` is logically
equivalent to `∃ st', eff.run h = .ok st' ∧ P st'` (for every hash seed `h`). -/
theorem effects_all_iff_run_of_deterministic {Data : Type} {addrW : Nat}
    (eff : Kraken.Effects Data addrW) (hdet : eff.deterministic = true)
    (h : UInt64) (P : Kraken.MachineState Data → Prop) :
    eff.All P ↔ ∃ st', eff.run h = .ok st' ∧ P st' := by
  rw [effects_all_iff_eval_of_deterministic eff hdet P]
  exact exists_congr fun st' =>
    and_congr_left fun _ => effectsEval?_iff_run_of_deterministic eff hdet h st'

private theorem require_access_deterministic {Data : Type} {addrW : Nat}
    (access : Std.Rco (Kraken.AddressBound addrW) → (Unit → Kraken.Effects Data addrW) →
      Kraken.Effects Data addrW)
    (hacc : ∀ sp ok, (access sp ok).deterministic = (ok ()).deterministic)
    (addr bytes : BitVec addrW) {ok : Unit → Kraken.Effects Data addrW}
    (hok : (ok ()).deterministic = true) :
    (Kraken.require_access access addr bytes ok).deterministic = true := by
  unfold Kraken.require_access; dsimp only
  split
  · rw [hacc]; exact hok
  · rw [hacc, hacc]; exact hok

theorem _root_.Kraken.RISCV.MachineData.load_deterministic {w : Nat} (s : MachineData w)
    (addr : BitVec w) (mw : MemWidth) {ret : mw.type → MachineData w → Effects w}
    (hret : ∀ v s', (ret v s').deterministic = true) :
    (s.load addr mw ret).deterministic = true := by
  unfold MachineData.load
  split
  · rfl
  · refine require_access_deterministic .require_read_access (fun _ _ => rfl) _ _ ?_
    cases Mem.loadInt s.dmem addr mw.bytes with | none => rfl | some i => exact hret _ s

theorem _root_.Kraken.RISCV.MachineData.store_deterministic {w : Nat} (s : MachineData w)
    (addr : BitVec w) {mw : MemWidth} (v : mw.type) {ret : MachineData w → Effects w}
    (hret : ∀ s', (ret s').deterministic = true) :
    (s.store addr v ret).deterministic = true := by
  unfold MachineData.store
  split
  · rfl
  · refine require_access_deterministic .require_write_access (fun _ _ => rfl) _ _ ?_
    cases Mem.loadInt s.dmem addr mw.bytes with | none => rfl | some _ => exact hret _

private theorem ite_deterministic {Data : Type} {addrW : Nat} (b : Bool)
    {e₁ e₂ : Kraken.Effects Data addrW}
    (h₁ : e₁.deterministic = true) (h₂ : e₂.deterministic = true) :
    (if b then e₁ else e₂).deterministic = true := by
  cases b <;> assumption

/-- Every RISC-V `Operation.interp` step is 100% deterministic (never uses `Effects.undefined`). -/
theorem _root_.Kraken.RISCV.Operation.interp_deterministic [Labels] (cfg : Config)
    (op : Operation) (p : Std.Rco Int64) (s : MachineData cfg.bits)
    {next : MachineData cfg.bits → Effects cfg.bits}
    {jmp : Int64 → MachineData cfg.bits → Effects cfg.bits}
    (hnext : ∀ s', (next s').deterministic = true)
    (hjmp : ∀ a s', (jmp a s').deterministic = true) :
    (op.interp cfg p s next jmp).deterministic = true := by
  by_cases hft : op.isFallthroughAluOrSys = true
  · rcases Operation.interp_of_fallthrough cfg op hft p s with ⟨_, _, heq⟩ | ⟨_, _, s', heq⟩
    · rw [heq]; rfl
    · rw [heq]; exact hnext s'
  · cases op with
    | JAL => exact hjmp _ _
    | JALR =>
      dsimp only [Operation.interp, MachineData.setReg]
      cases cfg.hasC with
      | true => exact hjmp _ _
      | false => exact ite_deterministic _ rfl (hjmp _ _)
    | BEQ | BNE | BLT | BGE | BLTU | BGEU =>
      dsimp only [Operation.interp]; exact ite_deterministic _ (hjmp _ _) (hnext _)
    | LB | LH | LW | LBU | LHU =>
      dsimp only [Operation.interp]; exact MachineData.load_deterministic _ _ _ (fun _ _ => hnext _)
    | LD | LWU =>
      dsimp only [Operation.interp]
      cases cfg.xlen with
      | RV32 => rfl
      | RV64 => exact MachineData.load_deterministic _ _ _ (fun _ _ => hnext _)
    | SB | SH | SW =>
      dsimp only [Operation.interp]; exact MachineData.store_deterministic _ _ _ hnext
    | SD =>
      dsimp only [Operation.interp]
      cases cfg.xlen with
      | RV32 => rfl
      | RV64 => exact MachineData.store_deterministic _ _ _ hnext
    | LR_W =>
      dsimp only [Operation.interp]
      cases cfg.hasA with
      | false => rfl
      | true => exact MachineData.load_deterministic _ _ _ (fun _ _ => hnext _)
    | SC_W =>
      dsimp only [Operation.interp]
      cases cfg.hasA with
      | false => rfl
      | true =>
        exact ite_deterministic _ rfl (ite_deterministic _
          (MachineData.store_deterministic _ _ _ (fun _ => hnext _)) (hnext _))
    | AMO_W =>
      dsimp only [Operation.interp]
      cases cfg.hasA with
      | false => rfl
      | true =>
        exact MachineData.load_deterministic _ _ _ (fun _ _ =>
          MachineData.store_deterministic _ _ _ (fun _ => hnext _))
    | MRET =>
      dsimp only [Operation.interp]
      cases cfg.priv with
      | U => rfl
      | M => exact ite_deterministic _ rfl (hjmp _ _)
    | _ => exact absurd rfl hft

theorem _root_.Kraken.RISCV.Instr.interp_deterministic [Labels] (cfg : Config) (i : Instr)
    (s : MachineData cfg.bits) (p : Std.Rco Int64)
    {next : MachineData cfg.bits → Effects cfg.bits}
    {jmp : Int64 → MachineData cfg.bits → Effects cfg.bits}
    (hnext : ∀ s', (next s').deterministic = true)
    (hjmp : ∀ a s', (jmp a s').deterministic = true) :
    (i.interp cfg s p next jmp).deterministic = true :=
  Operation.interp_deterministic cfg i.op p s hnext hjmp

theorem _root_.Kraken.RISCV.Directives.interp_deterministic [Labels] (cfg : Config)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64)
    {ret : Int64 → MachineData cfg.bits → Effects cfg.bits}
    (hret : ∀ pc' s', (ret pc' s').deterministic = true) :
    (Directives.interp cfg ds s pc ret).deterministic = true := by
  induction ds generalizing s pc with
  | nil => exact hret pc s
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    cases d with
    | label _ => exact ih s _
    | instr i => exact Instr.interp_deterministic cfg i s _ (fun s' => ih s' _) hret
    | byteArray bs =>
      dsimp only [Directives.interp, Directive.interp]; split <;> first | exact ih s _ | rfl
    | word n _ => cases n with | zero => exact ih s _ | succ _ => rfl
    | align _ pad =>
      dsimp only [Directives.interp, Directive.interp]
      split
      · exact ih s _
      · split
        · exact ih s _
        · cases pad <;> rfl
    | nop _ => exact ih s _
    | nops bytes =>
      dsimp only [Directives.interp, Directive.interp]; split <;> exact ih s _

theorem _root_.Kraken.RISCV.Executable.step_deterministic (cfg : Config) (e : Executable)
    (s : MachineState cfg.bits) :
    (Executable.step cfg e s .done).deterministic = true :=
  @Directives.interp_deterministic e.labels cfg (e.directivesAtAddress s.pc) s.data s.pc _
    (fun _ _ => rfl)

private theorem require_access_eval_ok {Data : Type} {addrW : Nat}
    (access : Std.Rco (Kraken.AddressBound addrW) → (Unit → Kraken.Effects Data addrW) →
      Kraken.Effects Data addrW)
    (hacc : ∀ sp ok, effectsEval? (access sp ok) = effectsEval? (ok ()))
    (addr bytes : BitVec addrW) (ok : Unit → Kraken.Effects Data addrW) :
    effectsEval? (Kraken.require_access access addr bytes ok) = effectsEval? (ok ()) := by
  unfold Kraken.require_access; dsimp only
  split
  · rw [hacc]
  · rw [hacc, hacc]

private theorem load_eval_pc_gen {w : Nat} (s : MachineData w) (addr : BitVec w) (mw : MemWidth)
    {ret : mw.type → MachineData w → Effects w} {pc' : Int64} {ms' : MachineState w}
    (hret : ∀ v s', ∀ {ms : MachineState w}, effectsEval? (ret v s') = some ms → ms.pc = pc')
    (h : effectsEval? (s.load addr mw ret) = some ms') : ms'.pc = pc' := by
  unfold MachineData.load at h
  split at h
  · cases h
  · rw [require_access_eval_ok .require_read_access (fun _ _ => rfl)] at h
    cases hm : Mem.loadInt s.dmem addr mw.bytes with
    | none => rw [hm] at h; cases h
    | some i => rw [hm] at h; exact hret _ s h

private theorem store_eval_pc_gen {w : Nat} (s : MachineData w) (addr : BitVec w) {mw : MemWidth}
    (v : mw.type) {ret : MachineData w → Effects w} {pc' : Int64} {ms' : MachineState w}
    (hret : ∀ s', ∀ {ms : MachineState w}, effectsEval? (ret s') = some ms → ms.pc = pc')
    (h : effectsEval? (s.store addr v ret) = some ms') : ms'.pc = pc' := by
  unfold MachineData.store at h
  split at h
  · cases h
  · rw [require_access_eval_ok .require_write_access (fun _ _ => rfl)] at h
    cases hm : Mem.loadInt s.dmem addr mw.bytes with
    | none => rw [hm] at h; cases h
    | some _ => rw [hm] at h; exact hret _ h

private theorem done_eval_pc {w : Nat} {d : MachineData w} {pc' : Int64} {ms' : MachineState w}
    (h : effectsEval? (Kraken.Effects.done ⟨d, pc'⟩ : Effects w) = some ms') : ms'.pc = pc' := by
  injection h with e; exact congrArg Kraken.MachineState.pc e.symm

private theorem done_eval_eq_pc {w : Nat} {d₁ d₂ : MachineData w} {pc₁ pc₂ : Int64}
    {ms₁' ms₂' : MachineState w}
    (h₁ : effectsEval? (Kraken.Effects.done ⟨d₁, pc₁⟩ : Effects w) = some ms₁')
    (h₂ : effectsEval? (Kraken.Effects.done ⟨d₂, pc₂⟩ : Effects w) = some ms₂')
    (hpc : pc₁ = pc₂) : ms₁'.pc = ms₂'.pc :=
  (done_eval_pc h₁).trans (hpc ▸ (done_eval_pc h₂).symm)

private theorem ite_done_eval_eq_pc {w : Nat} (b : Bool) {d₁ d₂ : MachineData w}
    {pc₁ pc₂ : Int64} {ms₁' ms₂' : MachineState w}
    (h₁ : effectsEval?
      (if b then (Kraken.Effects.done ⟨d₁, pc₁⟩ : Effects w) else .done ⟨d₁, pc₂⟩) = some ms₁')
    (h₂ : effectsEval?
      (if b then (Kraken.Effects.done ⟨d₂, pc₁⟩ : Effects w) else .done ⟨d₂, pc₂⟩) = some ms₂') :
    ms₁'.pc = ms₂'.pc := by
  cases b <;> exact done_eval_eq_pc h₁ h₂ rfl

/-- **Control-Flow Next-PC Adequacy (`Operation.leakEvents_determines_nextPc`, `<= std3`):**
across ALL RISC-V instructions and ALL timing profiles, equal `Operation.leakEvents` uniquely
determines the next PC produced by `Operation.interp`. -/
theorem _root_.Kraken.RISCV.Operation.leakEvents_determines_nextPc [Labels] (cfg : Config)
    (prof : CtProfile) (op : Operation) (p : Std.Rco Int64)
    (s₁ s₂ : MachineData cfg.bits) {ms₁' ms₂' : MachineState cfg.bits}
    (hleak : op.leakEvents cfg prof p s₁ = op.leakEvents cfg prof p s₂)
    (h₁ : effectsEval? (op.interp cfg p s₁ (fun d' => .done ⟨d', p.upper⟩)
            (fun a d' => .done ⟨d', a⟩)) = some ms₁')
    (h₂ : effectsEval? (op.interp cfg p s₂ (fun d' => .done ⟨d', p.upper⟩)
            (fun a d' => .done ⟨d', a⟩)) = some ms₂') :
    ms₁'.pc = ms₂'.pc := by
  by_cases hft : op.isFallthroughAluOrSys = true
  · rcases Operation.interp_of_fallthrough cfg op hft p s₁ with ⟨_, _, he₁⟩ | ⟨_, _, _, he₁⟩
    · rw [he₁] at h₁; cases h₁
    · rcases Operation.interp_of_fallthrough cfg op hft p s₂ with ⟨_, _, he₂⟩ | ⟨_, _, _, he₂⟩
      · rw [he₂] at h₂; cases h₂
      · rw [he₁] at h₁; rw [he₂] at h₂; exact done_eval_eq_pc h₁ h₂ rfl
  · have htaken := Operation.leakEvents_determines_isTaken cfg prof op p s₁ s₂ hleak
    cases op with
    | JAL => exact done_eval_eq_pc h₁ h₂ rfl
    | JALR _ rs1 offset =>
      dsimp only [Operation.leakEvents, Operation.ctClass] at hleak
      injection hleak with hev; injection hev with htgt
      dsimp only [Operation.interp, MachineData.setReg] at h₁ h₂
      cases hc : cfg.hasC <;> rw [hc] at h₁ h₂
      · dsimp only at h₁ h₂; rw [htgt] at h₁
        split at h₁
        · cases h₁
        · rename_i hnot; rw [ite_eq_right hnot] at h₂; exact done_eval_eq_pc h₁ h₂ rfl
      · exact done_eval_eq_pc h₁ h₂ (by rw [htgt])
    | BEQ | BNE | BLT | BGE | BLTU | BGEU =>
      dsimp only [Operation.isTaken] at htaken
      dsimp only [Operation.interp] at h₁ h₂
      rw [htaken] at h₁
      exact ite_done_eval_eq_pc _ h₁ h₂
    | LB | LH | LW | LBU | LHU =>
      dsimp only [Operation.interp] at h₁ h₂
      exact (load_eval_pc_gen _ _ _ (fun _ _ => done_eval_pc) h₁).trans
        (load_eval_pc_gen _ _ _ (fun _ _ => done_eval_pc) h₂).symm
    | LD | LWU =>
      dsimp only [Operation.interp] at h₁ h₂
      cases hx : cfg.xlen <;> rw [hx] at h₁ h₂
      · cases h₁
      · exact (load_eval_pc_gen _ _ _ (fun _ _ => done_eval_pc) h₁).trans
          (load_eval_pc_gen _ _ _ (fun _ _ => done_eval_pc) h₂).symm
    | SB | SH | SW =>
      dsimp only [Operation.interp] at h₁ h₂
      exact (store_eval_pc_gen _ _ _ (fun _ => done_eval_pc) h₁).trans
        (store_eval_pc_gen _ _ _ (fun _ => done_eval_pc) h₂).symm
    | SD =>
      dsimp only [Operation.interp] at h₁ h₂
      cases hx : cfg.xlen <;> rw [hx] at h₁ h₂
      · cases h₁
      · exact (store_eval_pc_gen _ _ _ (fun _ => done_eval_pc) h₁).trans
          (store_eval_pc_gen _ _ _ (fun _ => done_eval_pc) h₂).symm
    | LR_W =>
      dsimp only [Operation.interp] at h₁ h₂
      cases ha : cfg.hasA <;> rw [ha] at h₁ h₂
      · cases h₁
      · exact (load_eval_pc_gen _ _ _ (fun _ _ => done_eval_pc) h₁).trans
          (load_eval_pc_gen _ _ _ (fun _ _ => done_eval_pc) h₂).symm
    | SC_W =>
      dsimp only [Operation.interp] at h₁ h₂
      cases ha : cfg.hasA <;> rw [ha] at h₁ h₂
      · cases h₁
      · have hpc : ∀ (s : MachineData cfg.bits) {ms' : MachineState cfg.bits}
            {addr : BitVec cfg.bits} {v : BitVec 32}
            {ret : MachineData cfg.bits → Effects cfg.bits} {d : MachineData cfg.bits},
            (∀ s' {ms}, effectsEval? (ret s') = some ms → ms.pc = p.upper) →
            effectsEval? (if !isAligned .W32 addr then .gp_unaligned addr 4
              else if s.csrs.lrRes then s.store addr (mw := .W32) v ret
              else .done ⟨d, p.upper⟩) = some ms' → ms'.pc = p.upper := by
          intro s ms' addr v ret d hret h
          split at h
          · cases h
          · split at h
            · exact store_eval_pc_gen s addr v hret h
            · exact done_eval_pc h
        exact (hpc s₁ (fun _ => done_eval_pc) h₁).trans (hpc s₂ (fun _ => done_eval_pc) h₂).symm
    | AMO_W =>
      dsimp only [Operation.interp] at h₁ h₂
      cases ha : cfg.hasA <;> rw [ha] at h₁ h₂
      · cases h₁
      · exact (load_eval_pc_gen _ _ _
          (fun _ s' => store_eval_pc_gen s' _ _ (fun _ => done_eval_pc)) h₁).trans
          (load_eval_pc_gen _ _ _
            (fun _ s' => store_eval_pc_gen s' _ _ (fun _ => done_eval_pc)) h₂).symm
    | MRET =>
      dsimp only [Operation.leakEvents, Operation.ctClass] at hleak
      injection hleak with hev; injection hev with htgt
      dsimp only [Operation.interp] at h₁ h₂
      cases hp : cfg.priv <;> rw [hp] at h₁ h₂
      · cases h₁
      · dsimp only at h₁ h₂
        split at h₁; · cases h₁
        split at h₂; · cases h₂
        exact done_eval_eq_pc h₁ h₂ (by rw [htgt])
    | _ => exact absurd rfl hft

/-! ## 2. Directive-Level Constant-Time Omnisemantics (`stepCT`, `stepCTDelta`, `StepsCT`) -/

/-- Architectural machine state paired with its accumulated constant-time leakage trace. -/
structure MachineStateCT (w : Nat) where
  ms   : MachineState w
  leak : LeakTrace w

/-- Pure deterministic single-step directive-list leakage delta (single source of truth for
`stepCT`, `stepRelCT`, and `stepCTRun`). -/
@[expose] def Directives.stepCTDelta [Labels] (cfg : Config) (prof : CtProfile)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64) :
    LeakTrace cfg.bits :=
  match ds with
  | [] => []
  | { directive, size := sz } :: ds =>
    let nextPc : Int64 := pc + Int64.ofNat sz
    let p : Std.Rco Int64 := ⟨pc, nextPc⟩
    match directive with
    | .label _ => Directives.stepCTDelta cfg prof ds s nextPc
    | .byteArray bs => if bs.isEmpty then Directives.stepCTDelta cfg prof ds s nextPc else []
    | .word 0 _ => Directives.stepCTDelta cfg prof ds s nextPc
    | .word _ _ => []
    | .align alignment _ =>
      if alignment == 0 || pc == nextPc then Directives.stepCTDelta cfg prof ds s nextPc else []
    | .nop _ | .nops _ => Directives.stepCTDelta cfg prof ds s nextPc
    | .instr i =>
      let Δ₁ := i.leakEvents cfg prof p s
      match ds with
      | [] => Δ₁
      | _ :: _ =>
        if i.op.isTaken s.regs then Δ₁
        else
          let eff := i.interp cfg s p (fun s' => .done ⟨s', nextPc⟩) (fun a s' => .done ⟨s', a⟩)
          match effectsEval? eff with
          | some ms' => Δ₁ ++ Directives.stepCTDelta cfg prof ds ms'.data nextPc
          | none => Δ₁

/-- Pure single-step leakage delta of `exe : Executable` at state `ms`. -/
@[expose] def stepCTDelta (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) : LeakTrace cfg.bits :=
  letI := exe.labels
  Directives.stepCTDelta cfg prof (exe.directivesAtAddress ms.pc) ms.data ms.pc

/-- Single-step directive-level constant-time omnisemantics over `exe : Executable`,
defined directly via `step1` and `stepCTDelta` (single source of truth, matching `byteStepCT`). -/
@[expose] def stepCT (cfg : Config) (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg.bits) (Q : MachineStateCT cfg.bits → Prop) : Prop :=
  step1 cfg exe st.ms (fun ms' => Q ⟨ms', st.leak ++ stepCTDelta cfg prof exe st.ms⟩)

/-! ## 3. Core Meta-Theorems & Directive-Level Operational Semantics (`<= std3`) -/

/-- **Exact Directive-Level Factorization (`stepCT_iff_step1_delta`, `<= std3`):**
matches `byteStepCT_iff_byteStep1_delta` definitionally. -/
theorem stepCT_iff_step1_delta (cfg : Config) (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg.bits) (Q : MachineStateCT cfg.bits → Prop) :
    stepCT cfg prof exe st Q ↔
      step1 cfg exe st.ms (fun ms' => Q ⟨ms', st.leak ++ stepCTDelta cfg prof exe st.ms⟩) :=
  Iff.rfl

theorem stepCT_mono {cfg : Config} {prof : CtProfile} {exe : Executable}
    {st : MachineStateCT cfg.bits} {P Q : MachineStateCT cfg.bits → Prop}
    (hPQ : ∀ st', P st' → Q st') (h : stepCT cfg prof exe st P) :
    stepCT cfg prof exe st Q :=
  effects_all_mono (fun _ hp => hPQ _ hp) _ h

/-! ### 3.1 Exact Trace-Erasure Equivalence with `Kraken.RISCV.step1` -/

/-- **One-Step Trace Erasure (`stepCT_erasure_iff`, `<= std3`).** -/
theorem stepCT_erasure_iff (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (P : MachineState cfg.bits → Prop) :
    stepCT cfg prof exe ⟨ms, k⟩ (fun st' => P st'.ms) ↔ step1 cfg exe ms P :=
  Iff.rfl

/-- **Multi-Step Trace Erasure (`eventually_stepCT_erasure_iff`, `<= std3`).** -/
theorem eventually_stepCT_erasure_iff (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (P : MachineState cfg.bits → Prop) :
    Eventually (stepCT cfg prof exe) (fun st' => P st'.ms) ⟨ms, k⟩ ↔
      Eventually (step1 cfg exe) P ms := by
  constructor
  · intro hev
    generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at hev
    induction hev generalizing ms k with
    | done st hp => cases hst; exact .done ms hp
    | step st mid_p hstep _ ih =>
      cases hst
      refine Eventually.step ms (fun ms' => ∃ k', mid_p ⟨ms', k'⟩) ?_ ?_
      · rw [← stepCT_erasure_iff cfg prof exe ms k]
        exact stepCT_mono (fun st' hm => ⟨st'.leak, hm⟩) hstep
      · rintro ms' ⟨k', hm⟩; exact ih ⟨ms', k'⟩ hm ms' k' rfl
  · intro hev
    induction hev generalizing k with
    | done ms hp => exact Eventually.done (⟨ms, k⟩ : MachineStateCT cfg.bits) hp
    | step ms mid_p hstep _ ih =>
      refine Eventually.step (⟨ms, k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => mid_p st'.ms) hstep ?_
      intro st' hmid; exact ih st'.ms hmid st'.leak

/-! ### 3.2 Trace-Prefix Shift Invariance -/

/-- **One-Step Trace-Prefix Shift Invariance (`stepCT_shift_trace`, `<= std3`).** -/
theorem stepCT_shift_trace (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) (k₀ k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop) :
    stepCT cfg prof exe ⟨ms, k₀ ++ k⟩ Q ↔
      stepCT cfg prof exe ⟨ms, k⟩ (fun st' => Q ⟨st'.ms, k₀ ++ st'.leak⟩) := by
  unfold stepCT
  simp only [List.append_assoc]

/-- **Multi-Step Trace-Prefix Shift Invariance (`eventually_stepCT_shift_trace`, `<= std3`).** -/
theorem eventually_stepCT_shift_trace (cfg : Config) (prof : CtProfile) (exe : Executable)
    (ms : MachineState cfg.bits) (k₀ k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop) :
    Eventually (stepCT cfg prof exe) Q ⟨ms, k₀ ++ k⟩ ↔
      Eventually (stepCT cfg prof exe) (fun st' => Q ⟨st'.ms, k₀ ++ st'.leak⟩) ⟨ms, k⟩ := by
  constructor
  · intro hev
    generalize hst : (⟨ms, k₀ ++ k⟩ : MachineStateCT cfg.bits) = st at hev
    induction hev generalizing ms k with
    | done st hq => cases hst; exact Eventually.done (⟨ms, k⟩ : MachineStateCT cfg.bits) hq
    | step st mid_p hstep _ ih =>
      cases hst
      refine Eventually.step (⟨ms, k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => mid_p ⟨st'.ms, k₀ ++ st'.leak⟩)
        ((stepCT_shift_trace cfg prof exe ms k₀ k mid_p).mp hstep) ?_
      intro st' hmid; exact ih ⟨st'.ms, k₀ ++ st'.leak⟩ hmid st'.ms st'.leak rfl
  · intro hev
    generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at hev
    induction hev generalizing ms k with
    | done st hq => cases hst; exact Eventually.done (⟨ms, k₀ ++ k⟩ : MachineStateCT cfg.bits) hq
    | step st mid_p hstep _ ih =>
      cases hst
      refine Eventually.step (⟨ms, k₀ ++ k⟩ : MachineStateCT cfg.bits)
        (fun st' : MachineStateCT cfg.bits => ∃ k', st'.leak = k₀ ++ k' ∧ mid_p ⟨st'.ms, k'⟩) ?_ ?_
      · rw [stepCT_shift_trace cfg prof exe ms k₀ k]
        exact stepCT_mono (fun st' hm => ⟨st'.leak, rfl, hm⟩) hstep
      · rintro st' ⟨k', hk', hm⟩
        rcases st' with ⟨ms', leak'⟩; dsimp only at hk'; subst hk'
        exact ih ⟨ms', k'⟩ hm ms' k' rfl

/-! ### 3.3 General Profile Projection (`p₁.Refines p₂`) -/

theorem Directives.stepCTDelta_project [Labels] (cfg : Config)
    {p₁ p₂ : CtProfile} (href : p₁.Refines p₂)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg.bits) (pc : Int64) :
    LeakTrace.project p₂ (Directives.stepCTDelta cfg p₁ ds s pc) =
      Directives.stepCTDelta cfg p₂ ds s pc := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    cases d with
    | label _ => exact ih s (pc + Int64.ofNat sz)
    | byteArray bs =>
      dsimp only [Directives.stepCTDelta]
      split
      · exact ih s (pc + Int64.ofNat sz)
      · rfl
    | word n _ => cases n with | zero => exact ih s (pc + Int64.ofNat sz) | succ _ => rfl
    | align _ _ =>
      dsimp only [Directives.stepCTDelta]; split
      · exact ih s (pc + Int64.ofNat sz)
      · rfl
    | nop _ | nops _ => exact ih s (pc + Int64.ofNat sz)
    | instr i =>
      dsimp only [Directives.stepCTDelta]
      cases ds with
      | nil => exact Instr.leakEvents_project cfg href i _ s
      | cons d₂ ds' =>
        dsimp only
        split
        · exact Instr.leakEvents_project cfg href i _ s
        · cases effectsEval? (i.interp cfg s ⟨pc, pc + Int64.ofNat sz⟩
              (fun s' => .done ⟨s', pc + Int64.ofNat sz⟩) (fun a s' => .done ⟨s', a⟩)) with
          | none => exact Instr.leakEvents_project cfg href i _ s
          | some ms' =>
            rw [LeakTrace.project_append, Instr.leakEvents_project cfg href i _ s,
              ih ms'.data (pc + Int64.ofNat sz)]

/-- **One-Step Profile Projection (`stepCT_project_profile`, `<= std3`):**
for ANY profile refinement `p₁.Refines p₂` (e.g. `serialShiftEarlyOutMul → zkt` or `zkt → bao1x`),
every `p₁` step projects onto a `p₂` step via `LeakTrace.project p₂`. -/
theorem stepCT_project_profile (cfg : Config) {p₁ p₂ : CtProfile} (href : p₁.Refines p₂)
    (exe : Executable) (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop)
    (h : stepCT cfg p₁ exe ⟨ms, k⟩ Q) :
    stepCT cfg p₂ exe ⟨ms, LeakTrace.project p₂ k⟩
      (fun st' => ∃ k₁, LeakTrace.project p₂ k₁ = st'.leak ∧ Q ⟨st'.ms, k₁⟩) := by
  refine effects_all_mono (fun ms' hq => ?_) _ h
  refine ⟨k ++ stepCTDelta cfg p₁ exe ms, ?_, hq⟩
  rw [LeakTrace.project_append]
  exact congrArg (LeakTrace.project p₂ k ++ ·)
    (@Directives.stepCTDelta_project exe.labels cfg p₁ p₂ href
      (exe.directivesAtAddress ms.pc) ms.data ms.pc)

/-- **Multi-Step Profile Projection (`eventually_stepCT_project_profile`, `<= std3`).** -/
theorem eventually_stepCT_project_profile (cfg : Config) {p₁ p₂ : CtProfile} (href : p₁.Refines p₂)
    (exe : Executable) (ms : MachineState cfg.bits) (k : LeakTrace cfg.bits)
    (Q : MachineStateCT cfg.bits → Prop)
    (h : Eventually (stepCT cfg p₁ exe) Q ⟨ms, k⟩) :
    Eventually (stepCT cfg p₂ exe)
      (fun st' => ∃ k₁, LeakTrace.project p₂ k₁ = st'.leak ∧ Q ⟨st'.ms, k₁⟩)
      ⟨ms, LeakTrace.project p₂ k⟩ := by
  generalize hst : (⟨ms, k⟩ : MachineStateCT cfg.bits) = st at h
  induction h generalizing ms k with
  | done st hq =>
    cases hst
    exact Eventually.done (⟨ms, LeakTrace.project p₂ k⟩ : MachineStateCT cfg.bits) ⟨k, rfl, hq⟩
  | step st mid_p hstep _ ih =>
    cases hst
    refine Eventually.step (⟨ms, LeakTrace.project p₂ k⟩ : MachineStateCT cfg.bits)
      (fun st' : MachineStateCT cfg.bits =>
        ∃ k₁, LeakTrace.project p₂ k₁ = st'.leak ∧ mid_p ⟨st'.ms, k₁⟩)
      (stepCT_project_profile cfg href exe ms k mid_p hstep) ?_
    rintro st' ⟨k₁, hproj, hmid⟩
    rcases st' with ⟨ms', leak'⟩; dsimp only at hproj; subst hproj
    exact ih ⟨ms', k₁⟩ hmid ms' k₁ rfl

/-! ### 3.4 Configuration Monotonicity (`Config.SubConfig`) -/

private theorem load_all_to_done_gen {w : Nat} (s : MachineData w) (addr : BitVec w) (mw : MemWidth)
    {ret : mw.type → MachineData w → MachineData w} (pc' : Int64)
    {next : MachineData w → Effects w} {P : MachineState w → Prop}
    (h : (s.load addr mw (fun val s' => next (ret val s'))).All P) :
    (s.load addr mw (fun val s' => .done ⟨ret val s', pc'⟩)).All
      (fun ms' => (next ms'.data).All P) := by
  unfold MachineData.load at h ⊢
  split at h
  · rename_i hc; rw [ite_eq_left hc]; exact h
  · rename_i hc; rw [ite_eq_right hc]
    simp only [Kraken.Effects.All_require_read_access] at h ⊢
    cases hm : Mem.loadInt s.dmem addr mw.bytes <;> (rw [hm] at h; exact h)

private theorem store_all_to_done_gen {w : Nat} (s : MachineData w) (addr : BitVec w)
    {mw : MemWidth} (v : mw.type) {ret : MachineData w → MachineData w} (pc' : Int64)
    {next : MachineData w → Effects w} {P : MachineState w → Prop}
    (h : (s.store addr v (fun s' => next (ret s'))).All P) :
    (s.store addr v (fun s' => .done ⟨ret s', pc'⟩)).All
      (fun ms' => (next ms'.data).All P) := by
  unfold MachineData.store at h ⊢
  split at h
  · rename_i hc; rw [ite_eq_left hc]; exact h
  · rename_i hc; rw [ite_eq_right hc]
    simp only [Kraken.Effects.All_require_write_access] at h ⊢
    cases hm : Mem.loadInt s.dmem addr mw.bytes <;> (rw [hm] at h; exact h)

private theorem operation_interp_not_taken_ok [Labels] (cfg : Config) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg.bits) (hf : op.isTaken s.regs = false)
    {next : MachineData cfg.bits → Effects cfg.bits}
    {jmp : Int64 → MachineData cfg.bits → Effects cfg.bits}
    {P : MachineState cfg.bits → Prop}
    (hall : (op.interp cfg p s next jmp).All P) :
    ∃ ms', effectsEval?
      (op.interp cfg p s (fun s' => .done ⟨s', p.upper⟩) (fun a s' => .done ⟨s', a⟩)) =
      some ms' ∧ (next ms'.data).All P := by
  by_cases hft : op.isFallthroughAluOrSys = true
  · rcases Operation.interp_of_fallthrough cfg op hft p s with ⟨_, _, heq⟩ | ⟨_, _, s', heq⟩
    · rw [heq] at hall; exact hall.elim
    · rw [heq] at hall; exact ⟨⟨s', p.upper⟩, by rw [heq]; rfl, hall⟩
  · have hdet := Operation.interp_deterministic cfg op p s
      (next := fun s' => .done ⟨s', p.upper⟩) (jmp := fun a s' => .done ⟨s', a⟩)
      (fun _ => rfl) (fun _ _ => rfl)
    rw [← effects_all_iff_eval_of_deterministic _ hdet (fun ms' => (next ms'.data).All P)]
    cases op with
    | JAL | JALR | MRET => cases hf
    | BEQ | BNE | BLT | BGE | BLTU | BGEU =>
      dsimp only [Operation.isTaken] at hf
      dsimp only [Operation.interp] at hall ⊢
      rw [hf] at hall ⊢; exact hall
    | LB | LH | LW | LBU | LHU =>
      dsimp only [Operation.interp] at hall ⊢
      exact load_all_to_done_gen _ _ _ p.upper hall
    | LD | LWU =>
      dsimp only [Operation.interp] at hall ⊢
      cases hx : cfg.xlen <;> rw [hx] at hall
      · exact hall.elim
      · exact load_all_to_done_gen _ _ _ p.upper hall
    | SB | SH | SW =>
      dsimp only [Operation.interp] at hall ⊢
      exact store_all_to_done_gen _ _ _ (ret := id) p.upper hall
    | SD =>
      dsimp only [Operation.interp] at hall ⊢
      cases hx : cfg.xlen <;> rw [hx] at hall
      · exact hall.elim
      · exact store_all_to_done_gen _ _ _ (ret := id) p.upper hall
    | LR_W =>
      dsimp only [Operation.interp] at hall ⊢
      cases ha : cfg.hasA <;> rw [ha] at hall
      · exact hall.elim
      · exact load_all_to_done_gen _ _ _ p.upper hall
    | SC_W =>
      dsimp only [Operation.interp] at hall ⊢
      cases ha : cfg.hasA <;> rw [ha] at hall
      · exact hall.elim
      · dsimp only at hall ⊢
        split at hall
        · rename_i hc; rw [ite_eq_left hc]; exact hall
        · rename_i hc; rw [ite_eq_right hc]
          split at hall
          · rename_i hr; rw [ite_eq_left hr]
            exact store_all_to_done_gen _ _ _ p.upper hall
          · rename_i hr; rw [ite_eq_right hr]; exact hall
    | AMO_W =>
      dsimp only [Operation.interp] at hall ⊢
      cases ha : cfg.hasA <;> rw [ha] at hall
      · exact hall.elim
      · dsimp only at hall ⊢
        unfold MachineData.load at hall ⊢
        split at hall
        · rename_i hc; rw [ite_eq_left hc]; exact hall
        · rename_i hc; rw [ite_eq_right hc]
          simp only [Kraken.Effects.All_require_read_access] at hall ⊢
          cases hm : Mem.loadInt s.dmem _ 4 with
          | none => rw [hm] at hall; exact hall
          | some _ => rw [hm] at hall; exact store_all_to_done_gen _ _ _ p.upper hall
    | _ => exact absurd rfl hft

private theorem directives_stepCTDelta_mono_config [Labels] {cfg₁ cfg₂ : Config}
    (hsub : cfg₁.SubConfig cfg₂) {w : Nat} (hw₁ : cfg₁.bits = w) (hw₂ : cfg₂.bits = w)
    (prof : CtProfile)
    (ds : List (Kraken.Sized Directive)) (s : MachineData w) (pc : Int64)
    {P : MachineState w → Prop}
    (hsafe : (Directives.interp cfg₁ ds (hw₁ ▸ s) pc
      (fun pc' s' => .done ⟨s', pc'⟩)).All (hw₁ ▸ P)) :
    hw₁ ▸ Directives.stepCTDelta cfg₁ prof ds (hw₁ ▸ s) pc =
      hw₂ ▸ Directives.stepCTDelta cfg₂ prof ds (hw₂ ▸ s) pc := by
  have hsubCopy := hsub
  have hxlen : cfg₁.xlen = cfg₂.xlen := hsub.1
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  dsimp only at hxlen; subst hxlen
  dsimp only [Config.bits] at hw₁ hw₂
  subst hw₁
  have hw₂eq : hw₂ = rfl := Subsingleton.elim _ _
  subst hw₂eq
  let cfg₁ : Config := ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  let cfg₂ : Config := ⟨x₁, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  change (Directives.interp cfg₁ ds s pc (fun pc' s' => .done ⟨s', pc'⟩)).All P at hsafe
  change Directives.stepCTDelta cfg₁ prof ds s pc = Directives.stepCTDelta cfg₂ prof ds s pc
  change cfg₁.SubConfig cfg₂ at hsubCopy
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    cases d with
    | label _ => exact ih (pc + Int64.ofNat sz) s hsafe
    | byteArray bs =>
      dsimp only [Directives.interp, Directive.interp] at hsafe
      dsimp only [Directives.stepCTDelta]
      split at hsafe <;> rename_i hbs
      · rw [ite_eq_left hbs, ite_eq_left hbs]; exact ih (pc + Int64.ofNat sz) s hsafe
      · exact hsafe.elim
    | word n _ =>
      cases n with
      | zero => exact ih (pc + Int64.ofNat sz) s hsafe
      | succ _ => exact hsafe.elim
    | align _ _ =>
      dsimp only [Directives.interp, Directive.interp] at hsafe
      dsimp only [Directives.stepCTDelta]
      split at hsafe <;> rename_i ha
      · simp only [ha, Bool.true_or, ↓reduceIte]; exact ih (pc + Int64.ofNat sz) s hsafe
      · split at hsafe <;> rename_i heq
        · simp only [heq, Bool.or_true, ↓reduceIte]; exact ih (pc + Int64.ofNat sz) s hsafe
        · cases ‹Option Nat› <;> exact hsafe.elim
    | nop _ => exact ih (pc + Int64.ofNat sz) s hsafe
    | nops _ =>
      dsimp only [Directives.interp, Directive.interp] at hsafe
      split at hsafe <;> exact ih (pc + Int64.ofNat sz) s hsafe
    | instr i =>
      dsimp only [Directives.stepCTDelta]
      have hmret : i.op = .MRET → cfg₁.priv = .M := fun hmr => by
        have hen := Operation.interp_all_implies_isEnabled cfg₁ i.op
          ⟨pc, pc + Int64.ofNat sz⟩ s hsafe
        rw [hmr] at hen
        cases p₁ with | U => cases hen | M => rfl
      have hleak :
          i.leakEvents cfg₁ prof ⟨pc, pc + Int64.ofNat sz⟩ s =
            i.leakEvents cfg₂ prof ⟨pc, pc + Int64.ofNat sz⟩ s :=
        congrArg (LeakEvent.execPc pc :: ·)
          (Operation.leakEvents_mono_config hsubCopy prof i.op ⟨pc, pc + Int64.ofNat sz⟩ s hmret)
      cases ds with
      | nil => exact hleak
      | cons d₂ ds' =>
        dsimp only
        cases ht : i.op.isTaken s.regs with
        | true => simp only [↓reduceIte]; exact hleak
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [Directives.interp, Directive.interp, Instr.interp, Kraken.Effects.All]
            at hsafe
          obtain ⟨ms', hrun₁, hnext⟩ := operation_interp_not_taken_ok cfg₁ i.op
            ⟨pc, pc + Int64.ofNat sz⟩ s ht hsafe
          have hdet₁ := Instr.interp_deterministic cfg₁ i s ⟨pc, pc + Int64.ofNat sz⟩
            (next := fun s' => .done ⟨s', pc + Int64.ofNat sz⟩)
            (jmp := fun a s' => .done ⟨s', a⟩) (fun _ => rfl) (fun _ _ => rfl)
          have hdet₂ := Instr.interp_deterministic cfg₂ i s ⟨pc, pc + Int64.ofNat sz⟩
            (next := fun s' => .done ⟨s', pc + Int64.ofNat sz⟩)
            (jmp := fun a s' => .done ⟨s', a⟩) (fun _ => rfl) (fun _ _ => rfl)
          have hall₁ : (i.interp cfg₁ s ⟨pc, pc + Int64.ofNat sz⟩
              (fun s' => .done ⟨s', pc + Int64.ofNat sz⟩) (fun a s' => .done ⟨s', a⟩)).All
              (· = ms') :=
            (effects_all_iff_eval_of_deterministic _ hdet₁ _).mpr ⟨ms', hrun₁, rfl⟩
          have hall₂ := Instr.interp_mono_config (cfg₁ := cfg₁) (cfg₂ := cfg₂)
            hsubCopy i s ⟨pc, pc + Int64.ofNat sz⟩ _ _ _ hall₁
          obtain ⟨ms₂, hrun₂, rfl⟩ := (effects_all_iff_eval_of_deterministic _ hdet₂ _).mp hall₂
          have hrun₁' : effectsEval? (i.interp cfg₁ s ⟨pc, pc + Int64.ofNat sz⟩
              (fun s' => .done ⟨s', pc + Int64.ofNat sz⟩) (fun a s' => .done ⟨s', a⟩)) =
              some ms₂ := hrun₁
          rw [hrun₁', hrun₂]; dsimp only; rw [hleak]
          exact congrArg (i.leakEvents cfg₂ prof ⟨pc, pc + Int64.ofNat sz⟩ s ++ ·)
            (ih (pc + Int64.ofNat sz) ms₂.data hnext)

/-- **One-Step Config Monotonicity (`stepCT_mono_config`, `<= std3`).** -/
theorem stepCT_mono_config {cfg₁ cfg₂ : Config} (hcfg : cfg₁.SubConfig cfg₂)
    (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg₁.bits) (Q : MachineStateCT cfg₁.bits → Prop)
    (h : stepCT cfg₁ prof exe st Q) :
    stepCT cfg₂ prof exe (hcfg.bits_eq ▸ st) (hcfg.bits_eq ▸ Q) := by
  have hsubCopy := hcfg
  have hx : cfg₁.xlen = cfg₂.xlen := hcfg.1
  cases cfg₁; cases cfg₂
  dsimp only at hx; subst hx
  unfold stepCT at h ⊢
  have hdelta := @directives_stepCTDelta_mono_config exe.labels _ _ hsubCopy _ rfl rfl prof
    (exe.directivesAtAddress st.ms.pc) st.ms.data st.ms.pc _ h
  dsimp only [Config.SubConfig.bits_eq] at hsubCopy hdelta ⊢
  unfold stepCTDelta; rw [← hdelta]
  exact @Directives.interp_mono_config exe.labels _ _ hsubCopy
    (exe.directivesAtAddress st.ms.pc) st.ms.data st.ms.pc _ _ h

/-- **Multi-Step Config Monotonicity (`eventually_stepCT_mono_config`, `<= std3`).** -/
theorem eventually_stepCT_mono_config {cfg₁ cfg₂ : Config} (hcfg : cfg₁.SubConfig cfg₂)
    (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg₁.bits) (Q : MachineStateCT cfg₁.bits → Prop)
    (h : Eventually (stepCT cfg₁ prof exe) Q st) :
    Eventually (stepCT cfg₂ prof exe) (hcfg.bits_eq ▸ Q) (hcfg.bits_eq ▸ st) := by
  have hsubCopy := hcfg
  have hx : cfg₁.xlen = cfg₂.xlen := hcfg.1
  cases cfg₁; cases cfg₂
  dsimp only at hx; subst hx
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    exact .step s mid_p (stepCT_mono_config hsubCopy prof exe s mid_p hstep) ih

/-! ### 3.5 Symbolic Stepping, Label Monotonicity, and `WellFormedLayout` Helpers -/

theorem Directives.stepCTDelta_mono_labels {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
    (cfg : Config) (prof : CtProfile) (ds : List (Kraken.Sized Directive))
    (hb : ∀ c ∈ ds, ∀ l ∈ c.directive.usedLabels, (L₁.label? l).isSome)
    (s : MachineData cfg.bits) (pc : Int64) :
    @Directives.stepCTDelta L₁ cfg prof ds s pc =
      @Directives.stepCTDelta L₂ cfg prof ds s pc := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    rcases c with ⟨d, sz⟩
    have hb_hd := hb { directive := d, size := sz } List.mem_cons_self
    have hb_tl : ∀ c' ∈ ds, ∀ l ∈ c'.directive.usedLabels, (L₁.label? l).isSome :=
      fun c' hc' => hb c' (List.mem_cons_of_mem _ hc')
    cases d with
    | label _ => exact ih hb_tl s (pc + Int64.ofNat sz)
    | byteArray bs =>
      dsimp only [Directives.stepCTDelta]
      split
      · exact ih hb_tl s (pc + Int64.ofNat sz)
      · rfl
    | word n _ => cases n with | zero => exact ih hb_tl s (pc + Int64.ofNat sz) | succ _ => rfl
    | align _ _ =>
      dsimp only [Directives.stepCTDelta]; split
      · exact ih hb_tl s (pc + Int64.ofNat sz)
      · rfl
    | nop _ | nops _ => exact ih hb_tl s (pc + Int64.ofNat sz)
    | instr i =>
      dsimp only [Directives.stepCTDelta]
      have hleak :
          @Instr.leakEvents L₁ cfg prof i ⟨pc, pc + Int64.ofNat sz⟩ s =
            @Instr.leakEvents L₂ cfg prof i ⟨pc, pc + Int64.ofNat sz⟩ s := by
        unfold Instr.leakEvents
        exact congrArg (LeakEvent.execPc pc :: ·)
          (Operation.leakEvents_mono_labels hL cfg prof i.op hb_hd ⟨pc, pc + Int64.ofNat sz⟩ s)
      cases ds with
      | nil => exact hleak
      | cons d₂ ds' =>
        dsimp only
        rw [hleak]
        split
        · rfl
        · rw [Instr.interp_mono hL cfg i hb_hd]
          cases effectsEval? (@Instr.interp L₂ cfg i s ⟨pc, pc + Int64.ofNat sz⟩
              (fun s' => .done ⟨s', pc + Int64.ofNat sz⟩) (fun a s' => .done ⟨s', a⟩)) with
          | none => rfl
          | some ms' => exact congrArg (_ ++ ·) (ih hb_tl ms'.data (pc + Int64.ofNat sz))

theorem Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix [Labels] (cfg : Config)
    (prof : CtProfile) {p : Program} [l : Layout p] {pc : Int64}
    {rest : List (Kraken.Sized Directive)}
    (h : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress pc) rest)
    (s : MachineData cfg.bits) :
    Directives.stepCTDelta cfg prof (p.toExecutable.directivesAtAddress pc) s pc =
      Directives.stepCTDelta cfg prof rest s pc := by
  obtain ⟨pre, hpre, hz⟩ := h
  rw [hpre]
  have hmem := fun c (hc : c ∈ pre) => Kraken.Program.mem_of_zeroSizePrefix hpre hz hc
  clear hpre hz
  induction pre generalizing s with
  | nil => rfl
  | cons c pre ih =>
    obtain ⟨m, d', hd', rfl, hz0⟩ := hmem c List.mem_cons_self
    unfold Kraken.Layout.size at hz0
    rw [hd'] at hz0
    have hadd0 : pc + Int64.ofNat 0 = pc := by simp
    cases d' with
    | instr _ | nop _ => exact absurd hz0 (Nat.ne_of_gt (l.instrSize_pos m))
    | label _ =>
      dsimp only [List.cons_append, Directives.stepCTDelta]
      rw [hadd0]; exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
    | byteArray bs =>
      have hemp : bs.isEmpty = true := by simp [ByteArray.isEmpty, show bs.size = 0 from hz0]
      dsimp only [List.cons_append, Directives.stepCTDelta]
      simp only [hemp, hadd0, ↓reduceIte]
      exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
    | word bytes _ =>
      have h0 : bytes = 0 := hz0; subst h0
      dsimp only [List.cons_append, Directives.stepCTDelta]
      rw [hadd0]; exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
    | align _ _ =>
      dsimp only [List.cons_append, Directives.stepCTDelta]
      simp only [hadd0, beq_self_eq_true, Bool.or_true, ↓reduceIte]
      exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
    | nops _ =>
      dsimp only [List.cons_append, Directives.stepCTDelta]
      rw [hadd0]; exact ih s (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

/-- **Fragment-Embedding Monotonicity (`Eventually.stepCT_mono_of_zeroSizePrefix`, `<= std3`):**
wires `Operation.leakEvents_mono_labels` into `Eventually (stepCT ...)` matching
`Kraken.RISCV.Eventually.mono_of_zeroSizePrefix`. -/
theorem Eventually.stepCT_mono_of_zeroSizePrefix (cfg : Config) (prof : CtProfile)
    {p q : Program} [Kraken.Layout p] [Kraken.Layout q]
    (hlabels : p.toExecutable.labels ⊆ q.toExecutable.labels)
    (hbound : p.usedLabels ⊆ Kraken.Program.labels p)
    (hdirs : ∀ pc, Kraken.Program.ContainsAddr p pc →
      Kraken.ZeroSizePrefix (q.toExecutable.directivesAtAddress pc)
        (p.toExecutable.directivesAtAddress pc))
    {post : MachineStateCT cfg.bits → Prop} {init : MachineStateCT cfg.bits}
    (h : Eventually (stepCT cfg prof p.toExecutable) post init) :
    Eventually (stepCT cfg prof q.toExecutable) post init := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid_p hstep _ ih =>
    by_cases hpc : Kraken.Program.ContainsAddr p s.ms.pc
    · refine .step s mid_p ?_ ih
      dsimp only [stepCT, step1, Executable.step, stepCTDelta] at hstep ⊢
      have hb : ∀ c ∈ p.toExecutable.directivesAtAddress s.ms.pc,
          ∀ l ∈ Directive.usedLabels c.directive, (p.toExecutable.labels.label? l).isSome := by
        intro c hc l hl
        obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress p hc
        exact Kraken.label?_isSome_of_mem
          (hbound (List.mem_flatMap.mpr ⟨p[i], List.getElem_mem _, hl⟩))
      letI := q.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg (hdirs s.ms.pc hpc),
        Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof (hdirs s.ms.pc hpc),
        ← Directives.interp_mono hlabels cfg _ hb,
        ← Directives.stepCTDelta_mono_labels hlabels cfg prof _ hb]
      exact hstep
    · have hall0 : Kraken.ZeroSizePrefix (p.toExecutable.directivesAtAddress s.ms.pc) [] :=
        ⟨p.toExecutable.directivesAtAddress s.ms.pc, by simp,
          fun c hc => Classical.byContradiction fun hz =>
            hpc (Kraken.Program.containsAddr_of_mem_directivesAtAddress p hc
              (Nat.pos_of_ne_zero hz))⟩
      dsimp only [stepCT, step1, Executable.step, stepCTDelta] at hstep
      letI := p.toExecutable.labels
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hall0,
        Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof hall0] at hstep
      dsimp only [Directives.interp, Directives.stepCTDelta, Kraken.Effects.All] at hstep
      rw [List.append_nil] at hstep
      exact ih s hstep

/-- Symbolic single-instruction stepping rule for `stepCT` on a `[WellFormedLayout p]` program. -/
theorem stepCT_at_instr (cfg : Config) (prof : CtProfile) {p : Program} [l : WellFormedLayout p]
    {k : Nat} {i : Instr} (hd : p[k]? = some (.instr i))
    {post : MachineStateCT cfg.bits → Prop} {s : MachineData cfg.bits}
    {tr : LeakTrace cfg.bits}
    (h : letI := p.toExecutable.labels
      let span : Std.Rco Int64 := ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
      let tr' := tr ++ i.leakEvents cfg prof span s
      (i.interp cfg s span
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All (fun ms' =>
          Eventually (stepCT cfg prof p.toExecutable) post ⟨ms', tr'⟩)) :
    Eventually (stepCT cfg prof p.toExecutable) post ⟨⟨s, p.toExecutable.addrOf k⟩, tr⟩ := by
  have hpos : 0 < l.size k := by unfold Kraken.Layout.size; rw [hd]; exact l.instrSize_pos k
  have hc : p.toExecutable.program[k]? = some { directive := .instr i, size := l.size k } := by
    simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  refine Eventually.step (⟨⟨s, p.toExecutable.addrOf k⟩, tr⟩ : MachineStateCT cfg.bits)
    (fun st' => Eventually (stepCT cfg prof p.toExecutable) post st') ?_ (fun _ hm => hm)
  unfold stepCT step1 Executable.step stepCTDelta
  dsimp only
  have hz := Kraken.Program.directivesAtAddress_addrOf p hd hpos
  rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hz,
    Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof hz]
  dsimp only [Directives.interp, Directive.interp, Directives.stepCTDelta]
  rw [← hsucc]
  exact h

/-- Zero-size label address equality helper for stepping across `.label` directives. -/
theorem addrOf_succ_of_label {p : Program} [l : WellFormedLayout p] {k : Nat} {lbl : Label}
    (hd : p[k]? = some (.label lbl)) :
    p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
  have hsz : l.size k = 0 := by unfold Kraken.Layout.size; rw [hd]
  have hc : p.toExecutable.program[k]? = some { directive := .label lbl, size := 0 } := by
    rw [← hsz]; simp [Kraken.Layout.apply_getElem?, hd]
  simpa using p.toExecutable.addrOf_succ hc

/-- **Unified Symbolic Directive Stepping (`stepCT_at`, `<= std3`):**
matches `Kraken.RISCV.step_at` — automatically steps across `.label` (and any zero-size directive)
with zero trace change, and steps `.instr` via `stepCT_at_instr`. -/
theorem stepCT_at (cfg : Config) (prof : CtProfile) {p : Program} [l : WellFormedLayout p]
    {k : Nat} {d : Directive} (hd : p[k]? = some d)
    {post : MachineStateCT cfg.bits → Prop} {s : MachineData cfg.bits}
    {tr : LeakTrace cfg.bits}
    (h : letI := p.toExecutable.labels
      let span : Std.Rco Int64 := ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
      let tr' := tr ++ d.leakEvents cfg prof span s
      (d.interp cfg s span
        (fun s' => .done ⟨s', p.toExecutable.addrOf (k + 1)⟩)
        (fun a s' => .done ⟨s', a⟩)).All (fun ms' =>
          Eventually (stepCT cfg prof p.toExecutable) post ⟨ms', tr'⟩)) :
    Eventually (stepCT cfg prof p.toExecutable) post ⟨⟨s, p.toExecutable.addrOf k⟩, tr⟩ := by
  cases d with
  | instr i => exact stepCT_at_instr cfg prof hd h
  | label lbl =>
    have hsucc := addrOf_succ_of_label hd
    dsimp only [Directive.interp, Directive.leakEvents, Kraken.Effects.All] at h
    rw [hsucc, List.append_nil] at h; exact h
  | byteArray bs =>
    dsimp only [Directive.interp, Directive.leakEvents] at h
    by_cases hemp : bs.isEmpty = true
    · simp only [hemp, ↓reduceIte, Kraken.Effects.All, List.append_nil] at h
      have hsz : l.size k = 0 := by
        unfold Kraken.Layout.size; rw [hd]; simpa [ByteArray.isEmpty] using hemp
      have hc : p.toExecutable.program[k]? = some { directive := .byteArray bs, size := 0 } := by
        simp [Kraken.Layout.apply_getElem?, hd, hsz]
      have hsucc : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
        simpa using p.toExecutable.addrOf_succ hc
      rw [hsucc] at h; exact h
    · have hne : bs.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h; exact h.elim
  | word n e =>
    cases n with
    | zero =>
      dsimp only [Directive.interp, Directive.leakEvents, Kraken.Effects.All] at h
      have hsz : l.size k = 0 := by unfold Kraken.Layout.size; rw [hd]
      have hc : p.toExecutable.program[k]? = some { directive := .word 0 e, size := 0 } := by
        simp [Kraken.Layout.apply_getElem?, hd, hsz]
      have hsucc : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
        simpa using p.toExecutable.addrOf_succ hc
      rw [hsucc, List.append_nil] at h; exact h
    | succ m => exact h.elim
  | align a pad =>
    have hc : p.toExecutable.program[k]? =
        some { directive := .align a pad, size := l.size k } := by
      simp [Kraken.Layout.apply_getElem?, hd]
    have hsucc := p.toExecutable.addrOf_succ hc
    match hsize : l.size k with
    | 0 =>
      have haddr : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
        simpa [hsize] using hsucc
      dsimp only [Directive.interp, Directive.leakEvents] at h
      simp only [haddr, beq_self_eq_true, ↓reduceIte, ite_self, Kraken.Effects.All,
        List.append_nil] at h
      exact h
    | _ + 1 =>
      letI : Labels := p.toExecutable.labels
      refine Eventually.step (⟨⟨s, p.toExecutable.addrOf k⟩, tr⟩ : MachineStateCT cfg.bits)
        (fun st' => Eventually (stepCT cfg prof p.toExecutable) post st') ?_ (fun _ hm => hm)
      unfold stepCT step1 Executable.step stepCTDelta
      dsimp only
      have hz := Kraken.Program.directivesAtAddress_addrOf p hd (by omega)
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hz,
        Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof hz]
      dsimp only [Directives.interp, Directives.stepCTDelta]
      rw [← hsucc]
      dsimp only [Directive.interp, Directive.leakEvents] at h ⊢
      split at h <;> rename_i ha
      · simp only [ha, Bool.true_or, ↓reduceIte, List.append_nil] at h ⊢; exact h
      · split at h <;> rename_i heq
        · simp only [ha, heq, Bool.false_eq_true, Bool.or_true, ↓reduceIte, List.append_nil] at h ⊢
          exact h
        · cases pad <;> exact h.elim
  | nop n =>
    have hpos : 0 < l.size k := by unfold Kraken.Layout.size; rw [hd]; exact l.instrSize_pos k
    have hc : p.toExecutable.program[k]? = some { directive := .nop n, size := l.size k } := by
      simp [Kraken.Layout.apply_getElem?, hd]
    have hsucc := p.toExecutable.addrOf_succ hc
    letI : Labels := p.toExecutable.labels
    refine Eventually.step (⟨⟨s, p.toExecutable.addrOf k⟩, tr⟩ : MachineStateCT cfg.bits)
      (fun st' => Eventually (stepCT cfg prof p.toExecutable) post st') ?_ (fun _ hm => hm)
    unfold stepCT step1 Executable.step stepCTDelta
    dsimp only
    have hz := Kraken.Program.directivesAtAddress_addrOf p hd hpos
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hz,
      Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof hz]
    dsimp only [Directives.interp, Directive.interp, Directives.stepCTDelta]
    rw [← hsucc, List.append_nil]
    dsimp only [Directive.interp, Directive.leakEvents] at h
    rw [List.append_nil] at h
    exact h
  | nops bytes =>
    have hc : p.toExecutable.program[k]? = some { directive := .nops bytes, size := l.size k } := by
      simp [Kraken.Layout.apply_getElem?, hd]
    have hsucc := p.toExecutable.addrOf_succ hc
    have hsz : l.size k = bytes := by unfold Kraken.Layout.size; rw [hd]
    cases bytes with
    | zero =>
      have haddr : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by
        simpa [hsz] using hsucc
      simpa [Directive.interp, Directive.leakEvents, haddr, Kraken.Effects.All] using h
    | succ m =>
      letI : Labels := p.toExecutable.labels
      refine Eventually.step (⟨⟨s, p.toExecutable.addrOf k⟩, tr⟩ : MachineStateCT cfg.bits)
        (fun st' => Eventually (stepCT cfg prof p.toExecutable) post st') ?_ (fun _ hm => hm)
      unfold stepCT step1 Executable.step stepCTDelta
      dsimp only
      have hz := Kraken.Program.directivesAtAddress_addrOf p hd (by omega)
      rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hz,
        Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof hz]
      dsimp only [Directives.interp, Directive.interp, Directives.stepCTDelta]
      rw [← hsucc, List.append_nil]
      dsimp only [Directive.interp, Directive.leakEvents] at h
      rw [List.append_nil] at h
      exact h

/-- Any non-empty `[WellFormedLayout p]` program whose final directive has positive size (e.g.
an `.instr`) has NO directives at `p.toExecutable.addrOf p.length`, making `addrOf p.length`
an absorbing terminal exit PC for `HasPubLeakAt` / `IsConstantTimeAt`. -/
theorem directivesAtAddress_addrOf_length {p : Program} [l : WellFormedLayout p]
    (hne : 0 < p.length) (hlast : 0 < l.size (p.length - 1)) :
    p.toExecutable.directivesAtAddress (p.toExecutable.addrOf p.length) = [] := by
  cases h : p.toExecutable.directivesAtAddress (p.toExecutable.addrOf p.length) with
  | nil => rfl
  | cons c cs =>
    exfalso
    have hmem : c ∈ p.toExecutable.directivesAtAddress (p.toExecutable.addrOf p.length) := by
      rw [h]; exact List.mem_cons_self
    obtain ⟨i, _, hiAddr⟩ := Kraken.Program.mem_directivesAtAddress p hmem
    have hlast_c : p.toExecutable.program[p.length - 1]? =
        some { directive := p[p.length - 1]'(by omega), size := l.size (p.length - 1) } := by
      simp [Kraken.Layout.apply_getElem?,
        List.getElem?_eq_getElem (by omega : p.length - 1 < p.length)]
    have hlast_succ : p.toExecutable.sizeBefore p.length =
        p.toExecutable.sizeBefore (p.length - 1) + l.size (p.length - 1) := by
      have h1 := p.toExecutable.sizeBefore_succ hlast_c
      simpa [Nat.sub_add_cancel hne] using h1
    have hmono := p.toExecutable.sizeBefore_mono (by omega : i.val ≤ p.length - 1)
    have hlt_size : p.toExecutable.sizeBefore i.val < p.toExecutable.sizeBefore p.length := by
      omega
    have hlen_eq : p.toExecutable.sizeBefore p.length = p.size := by
      unfold Kraken.Executable.sizeBefore
      have hlen : p.toExecutable.program.length = p.length := by simp [Kraken.Layout.apply]
      rw [List.take_of_length_le (Nat.le_of_eq hlen)]
      exact Kraken.Program.map_size_toExecutable_eq p
    have hlt64 : p.toExecutable.sizeBefore p.length < 2 ^ 64 := hlen_eq ▸ l.no_overflow
    have hne_ofNat : Int64.ofNat (p.toExecutable.sizeBefore i.val) ≠
        Int64.ofNat (p.toExecutable.sizeBefore p.length) := by
      intro heq
      have hval := congrArg (fun x : Int64 => x.toUInt64.toNat) heq
      have hnat : ∀ n, n < 2 ^ 64 → (Int64.ofNat n).toUInt64.toNat = n := fun n hn => by
        change n % 2 ^ 64 = n; exact Nat.mod_eq_of_lt hn
      rw [hnat _ (by omega), hnat _ hlt64] at hval; omega
    unfold Kraken.Executable.addrOf at hiAddr
    exact hne_ofNat (by have h1 := congrArg (fun x => x - p.toExecutable.startAddr) hiAddr; grind)

/-! ### 3.6 Directive-Level Operational Semantics (`stepRelCT`, `StepsCT`, `stepCTRun`) -/

/-- Operational single-step directive-level constant-time transition relation dual to `stepCT`. -/
@[expose] def stepRelCT (cfg : Config) (prof : CtProfile) (exe : Executable)
    (st st' : MachineStateCT cfg.bits) : Prop :=
  effectsEval? (Executable.step cfg exe st.ms .done) = some st'.ms ∧
    st'.leak = st.leak ++ stepCTDelta cfg prof exe st.ms

/-- Determinism of `stepRelCT`. -/
theorem stepRelCT_det {cfg : Config} {prof : CtProfile} {exe : Executable}
    {st st₁ st₂ : MachineStateCT cfg.bits}
    (h₁ : stepRelCT cfg prof exe st st₁) (h₂ : stepRelCT cfg prof exe st st₂) :
    st₁ = st₂ := by
  rcases st₁ with ⟨ms₁, k₁⟩; rcases st₂ with ⟨ms₂, k₂⟩
  rcases h₁ with ⟨hr₁, hk₁⟩; rcases h₂ with ⟨hr₂, hk₂⟩
  dsimp only at hr₁ hr₂ hk₁ hk₂
  rw [hr₁] at hr₂; injection hr₂ with hms; rw [hms, hk₁, hk₂]

theorem stepRelCT_sound {cfg : Config} {prof : CtProfile} {exe : Executable}
    {st st' : MachineStateCT cfg.bits} {P : MachineStateCT cfg.bits → Prop}
    (hstep : stepCT cfg prof exe st P) (hr : stepRelCT cfg prof exe st st') : P st' := by
  have hdet := Executable.step_deterministic cfg exe st.ms
  obtain ⟨ms, hrun, hp⟩ := (effects_all_iff_eval_of_deterministic _ hdet _).mp hstep
  rcases st' with ⟨ms', leak'⟩; rcases hr with ⟨hrun', hleak'⟩
  dsimp only at hrun' hleak'
  rw [hrun] at hrun'; injection hrun' with hms; subst hms; rw [hleak']; exact hp

theorem stepRelCT_exists {cfg : Config} {prof : CtProfile} {exe : Executable}
    {st : MachineStateCT cfg.bits} {P : MachineStateCT cfg.bits → Prop}
    (hstep : stepCT cfg prof exe st P) :
    ∃ st', stepRelCT cfg prof exe st st' ∧ P st' := by
  have hdet := Executable.step_deterministic cfg exe st.ms
  obtain ⟨ms', hrun, hp⟩ := (effects_all_iff_eval_of_deterministic _ hdet _).mp hstep
  exact ⟨⟨ms', st.leak ++ stepCTDelta cfg prof exe st.ms⟩, ⟨hrun, rfl⟩, hp⟩

/-- Multi-step operational directive-level constant-time trace closure (`stepRelCT*`). -/
inductive StepsCT (cfg : Config) (prof : CtProfile) (exe : Executable) :
    MachineStateCT cfg.bits → MachineStateCT cfg.bits → Prop where
  | refl (st : MachineStateCT cfg.bits) : StepsCT cfg prof exe st st
  | step {st st₁ st₂ : MachineStateCT cfg.bits} :
      stepRelCT cfg prof exe st st₁ →
      StepsCT cfg prof exe st₁ st₂ →
      StepsCT cfg prof exe st st₂

/-- **Totality of `Eventually (stepCT ...)` (`eventually_ct_exists_steps`, `<= std3`).** -/
theorem eventually_ct_exists_steps {cfg : Config} {prof : CtProfile} {exe : Executable}
    {P : MachineStateCT cfg.bits → Prop} {st₀ : MachineStateCT cfg.bits}
    (hev : Eventually (stepCT cfg prof exe) P st₀) :
    ∃ st', StepsCT cfg prof exe st₀ st' ∧ P st' := by
  induction hev with
  | done s hp => exact ⟨s, .refl s, hp⟩
  | step s _ hs _ ih =>
    obtain ⟨m, hr, hmid⟩ := stepRelCT_exists hs
    obtain ⟨st', hsteps, hp⟩ := ih m hmid
    exact ⟨st', .step hr hsteps, hp⟩

theorem stepRelCT_stutter_of_nil {cfg : Config} {prof : CtProfile} {exe : Executable}
    {exit : Int64} (hexit : exe.directivesAtAddress exit = []) :
    ∀ st st', st.ms.pc = exit → (stepRelCT cfg prof exe st st' ↔ st' = st) := by
  intro st st' hpc
  unfold stepRelCT Executable.step stepCTDelta; dsimp only
  rw [hpc, hexit]
  dsimp only [Directives.interp, Directives.stepCTDelta, effectsEval?]
  rw [List.append_nil]
  rcases st with ⟨⟨d, pc⟩, k⟩; rcases st' with ⟨⟨d', pc'⟩, k'⟩
  dsimp only at hpc ⊢; subst hpc
  constructor
  · rintro ⟨h1, h2⟩; injection h1 with hms; rw [← hms, h2]
  · intro heq; cases heq; exact ⟨rfl, rfl⟩

private theorem stepsCT_stutter_of_pc_eq {cfg : Config} {prof : CtProfile} {exe : Executable}
    {exit : Int64} (hexit : exe.directivesAtAddress exit = [])
    {st st' : MachineStateCT cfg.bits}
    (hsteps : StepsCT cfg prof exe st st') (hpc : st.ms.pc = exit) : st' = st := by
  induction hsteps with
  | refl _ => rfl
  | step hs _ ih =>
    obtain rfl := (stepRelCT_stutter_of_nil hexit _ _ hpc).mp hs
    exact ih hpc

/-- **Operational Constant-Time Soundness at Absorbing Exit (`eventually_ct_sound_at_exit`,
`<= std3`).** -/
theorem eventually_ct_sound_at_exit {cfg : Config} {prof : CtProfile} {exe : Executable}
    {exit : Int64} (hexit : exe.directivesAtAddress exit = [])
    {P : MachineStateCT cfg.bits → Prop} {st₀ st' : MachineStateCT cfg.bits}
    (hev : Eventually (stepCT cfg prof exe) (fun st => st.ms.pc = exit ∧ P st) st₀)
    (hsteps : StepsCT cfg prof exe st₀ st') (hpc : st'.ms.pc = exit) : P st' := by
  induction hev with
  | done s hp => rw [stepsCT_stutter_of_pc_eq hexit hsteps hp.1]; exact hp.2
  | step _ _ hs _ ih =>
    cases hsteps with
    | refl =>
      have hstut : stepRelCT cfg prof exe st' st' :=
        (stepRelCT_stutter_of_nil hexit st' st' hpc).mpr rfl
      exact ih st' (stepRelCT_sound hs hstut) (.refl st')
    | step hsr hrest => exact ih _ (stepRelCT_sound hs hsr) hrest

/-- Concrete deterministic single-step runner for directive-level `stepCT` (linked directly to
`stepRelCT` via `stepCTRun_sound`). -/
@[expose] def stepCTRun (cfg : Config) (prof : CtProfile) (exe : Executable)
    (st : MachineStateCT cfg.bits) : Except String (MachineStateCT cfg.bits) :=
  ((Executable.step cfg exe st.ms .done).run 0).map
    (fun ms' => ⟨ms', st.leak ++ stepCTDelta cfg prof exe st.ms⟩)

theorem stepCTRun_sound {cfg : Config} {prof : CtProfile} {exe : Executable}
    {st st' : MachineStateCT cfg.bits}
    (h : stepCTRun cfg prof exe st = .ok st') :
    stepRelCT cfg prof exe st st' := by
  unfold stepCTRun at h
  cases hrun : (Executable.step cfg exe st.ms .done).run 0 with
  | error e => rw [hrun] at h; cases h
  | ok ms' =>
    rw [hrun] at h; injection h with heq; subst heq
    have hdet := Executable.step_deterministic cfg exe st.ms
    exact ⟨(effectsEval?_iff_run_of_deterministic _ hdet 0 ms').mpr hrun, rfl⟩

/-- **Executable-Level Control-Flow Adequacy (`stepRelCT_leak_determines_nextPc`, `<= std3`):**
at any instruction address `addrOf k` in a `[WellFormedLayout p]` program, the tuple
`(cfg, p, addrOf k, stepCTDelta)` uniquely determines the next PC `st'.ms.pc`. -/
theorem stepRelCT_leak_determines_nextPc {cfg : Config} {prof : CtProfile}
    {p : Program} [l : WellFormedLayout p] {k : Nat} {i : Instr}
    (hd : p[k]? = some (.instr i))
    {st₁ st₁' st₂ st₂' : MachineStateCT cfg.bits}
    (hpc₁ : st₁.ms.pc = p.toExecutable.addrOf k)
    (hpc₂ : st₂.ms.pc = p.toExecutable.addrOf k)
    (hr₁ : stepRelCT cfg prof p.toExecutable st₁ st₁')
    (hr₂ : stepRelCT cfg prof p.toExecutable st₂ st₂')
    (hdelta : stepCTDelta cfg prof p.toExecutable st₁.ms =
      stepCTDelta cfg prof p.toExecutable st₂.ms) :
    st₁'.ms.pc = st₂'.ms.pc := by
  have hpos : 0 < l.size k := by unfold Kraken.Layout.size; rw [hd]; exact l.instrSize_pos k
  have hz := Kraken.Program.directivesAtAddress_addrOf p hd hpos
  letI : Labels := p.toExecutable.labels
  unfold stepCTDelta at hdelta
  rw [hpc₁, hpc₂,
    Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof hz,
    Directives.stepCTDelta_directivesAtAddress_of_zeroSizePrefix cfg prof hz] at hdelta
  dsimp only [Directives.stepCTDelta, Instr.leakEvents] at hdelta
  injection hdelta with _ hopLeak
  have hrun₁ := hr₁.1; have hrun₂ := hr₂.1
  unfold Executable.step at hrun₁ hrun₂
  rw [hpc₁, Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hz] at hrun₁
  rw [hpc₂, Directives.interp_directivesAtAddress_of_zeroSizePrefix cfg hz] at hrun₂
  dsimp only [Directives.interp, Directive.interp, Instr.interp, effectsEval?] at hrun₁ hrun₂
  exact Operation.leakEvents_determines_nextPc cfg prof i.op
    ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf k + Int64.ofNat (l.size k)⟩
    st₁.ms.data st₂.ms.data hopLeak hrun₁ hrun₂

/-! ## 4. Absorbing-Exit Constant-Time Contract (`IsConstantTimeAt`) & Noninterference -/

/-- Explicit-predictor single-copy constant-time + functional-correctness contract with built-in
absorbing terminal PC `exit : Pub → Int64` (`exe.directivesAtAddress (exit pub) = []`), ruling
out early-`Eventually.done` vacuity by construction. -/
@[expose] def HasPubLeakAt {Pub Sec : Type} (cfg : Config) (prof : CtProfile) (exe : Executable)
    (exit : Pub → Int64)
    (mkInit : Pub → Sec → MachineState cfg.bits)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState cfg.bits → Prop)
    (pubLeak : Pub → LeakTrace cfg.bits) : Prop :=
  (∀ pub, exe.directivesAtAddress (exit pub) = []) ∧
  ∀ (pub : Pub) (sec : Sec) (k₀ : LeakTrace cfg.bits), valid pub sec →
    Eventually (stepCT cfg prof exe)
      (fun st' => st'.ms.pc = exit pub ∧ funcPost pub sec st'.ms ∧ st'.leak = k₀ ++ pubLeak pub)
      ⟨mkInit pub sec, k₀⟩

/-- Existential single-copy constant-time contract with absorbing terminal exit `exit`: there
exists a single secret-independent leakage predictor `pubLeak : Pub → LeakTrace cfg.bits`
(quantified OUTSIDE `sec`!) satisfying `HasPubLeakAt`. -/
@[expose] def IsConstantTimeAt {Pub Sec : Type} (cfg : Config) (prof : CtProfile)
    (exe : Executable) (exit : Pub → Int64)
    (mkInit : Pub → Sec → MachineState cfg.bits)
    (valid : Pub → Sec → Prop)
    (funcPost : Pub → Sec → MachineState cfg.bits → Prop) : Prop :=
  ∃ pubLeak : Pub → LeakTrace cfg.bits,
    HasPubLeakAt cfg prof exe exit mkInit valid funcPost pubLeak

theorem HasPubLeakAt.of_nil {Pub Sec : Type} {cfg : Config} {prof : CtProfile} {exe : Executable}
    {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    {pubLeak : Pub → LeakTrace cfg.bits}
    (hexit : ∀ pub, exe.directivesAtAddress (exit pub) = [])
    (h : ∀ pub sec, valid pub sec →
      Eventually (stepCT cfg prof exe)
        (fun st' => st'.ms.pc = exit pub ∧ funcPost pub sec st'.ms ∧ st'.leak = pubLeak pub)
        ⟨mkInit pub sec, []⟩) :
    HasPubLeakAt cfg prof exe exit mkInit valid funcPost pubLeak := by
  refine ⟨hexit, fun pub sec k₀ hv => ?_⟩
  have hshift := (eventually_stepCT_shift_trace cfg prof exe (mkInit pub sec) k₀ []
    (fun st' => st'.ms.pc = exit pub ∧ funcPost pub sec st'.ms ∧ st'.leak = k₀ ++ pubLeak pub)).mpr
  rw [List.append_nil] at hshift
  refine hshift (eventually_weaken _ _ _ _ ?_ (h pub sec hv))
  intro st' ⟨hpc, hf, hl⟩; exact ⟨hpc, hf, congrArg (k₀ ++ ·) hl⟩

/-- **Omnisemantic Two-Run Noninterference (`IsConstantTimeAt.noninterference`, `<= std3`).** -/
theorem IsConstantTimeAt.noninterference {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {exe : Executable} {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : IsConstantTimeAt cfg prof exe exit mkInit valid funcPost)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (k₀ : LeakTrace cfg.bits := []) :
    ∃ L : LeakTrace cfg.bits,
      Eventually (stepCT cfg prof exe)
        (fun st' => st'.ms.pc = exit pub ∧ funcPost pub sec₁ st'.ms ∧ st'.leak = k₀ ++ L)
        ⟨mkInit pub sec₁, k₀⟩ ∧
      Eventually (stepCT cfg prof exe)
        (fun st' => st'.ms.pc = exit pub ∧ funcPost pub sec₂ st'.ms ∧ st'.leak = k₀ ++ L)
        ⟨mkInit pub sec₂, k₀⟩ := by
  obtain ⟨pubLeak, _, hpub⟩ := hct
  exact ⟨pubLeak pub, hpub pub sec₁ k₀ hv₁, hpub pub sec₂ k₀ hv₂⟩

/-- **Total Operational Noninterference (`IsConstantTimeAt.noninterference_operational_total`,
`<= std3`):** packages BOTH existence of terminating operational `StepsCT` runs to `exit pub` AND
exact final trace equality `st₁'.leak = st₂'.leak` + functional correctness across ANY two
operational runs reaching `exit pub` from secrets `sec₁, sec₂`. -/
theorem IsConstantTimeAt.noninterference_operational_total
    {Pub Sec : Type} {cfg : Config} {prof : CtProfile} {exe : Executable}
    {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : IsConstantTimeAt cfg prof exe exit mkInit valid funcPost)
    {pub : Pub} {sec₁ sec₂ : Sec} (hv₁ : valid pub sec₁) (hv₂ : valid pub sec₂)
    (k₀ : LeakTrace cfg.bits := []) :
    (∃ st₁', StepsCT cfg prof exe ⟨mkInit pub sec₁, k₀⟩ st₁' ∧ st₁'.ms.pc = exit pub) ∧
    (∃ st₂', StepsCT cfg prof exe ⟨mkInit pub sec₂, k₀⟩ st₂' ∧ st₂'.ms.pc = exit pub) ∧
    (∀ st₁' st₂',
      StepsCT cfg prof exe ⟨mkInit pub sec₁, k₀⟩ st₁' → st₁'.ms.pc = exit pub →
      StepsCT cfg prof exe ⟨mkInit pub sec₂, k₀⟩ st₂' → st₂'.ms.pc = exit pub →
      st₁'.leak = st₂'.leak ∧ funcPost pub sec₁ st₁'.ms ∧ funcPost pub sec₂ st₂'.ms) := by
  obtain ⟨pubLeak, hexit, hpub⟩ := hct
  have hev₁ := hpub pub sec₁ k₀ hv₁
  have hev₂ := hpub pub sec₂ k₀ hv₂
  obtain ⟨st₁, hs₁, hpc₁, _, _⟩ := eventually_ct_exists_steps hev₁
  obtain ⟨st₂, hs₂, hpc₂, _, _⟩ := eventually_ct_exists_steps hev₂
  refine ⟨⟨st₁, hs₁, hpc₁⟩, ⟨st₂, hs₂, hpc₂⟩, fun r₁ r₂ hr₁ hrpc₁ hr₂ hrpc₂ => ?_⟩
  have h1 := eventually_ct_sound_at_exit (hexit pub)
    (P := fun st => funcPost pub sec₁ st.ms ∧ st.leak = k₀ ++ pubLeak pub) hev₁ hr₁ hrpc₁
  have h2 := eventually_ct_sound_at_exit (hexit pub)
    (P := fun st => funcPost pub sec₂ st.ms ∧ st.leak = k₀ ++ pubLeak pub) hev₂ hr₂ hrpc₂
  exact ⟨h1.2.trans h2.2.symm, h1.1, h2.1⟩

/-- Project `IsConstantTimeAt` directly to standard functional correctness under `step1`. -/
theorem IsConstantTimeAt.to_functional {Pub Sec : Type} {cfg : Config} {prof : CtProfile}
    {exe : Executable} {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : IsConstantTimeAt cfg prof exe exit mkInit valid funcPost)
    {pub : Pub} {sec : Sec} (hv : valid pub sec) :
    Eventually (step1 cfg exe) (fun ms' => ms'.pc = exit pub ∧ funcPost pub sec ms')
      (mkInit pub sec) := by
  obtain ⟨pubLeak, _, hpub⟩ := hct
  rw [← eventually_stepCT_erasure_iff cfg prof exe (mkInit pub sec) []]
  exact eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩) (hpub pub sec [] hv)

/-- Any program constant-time under `p₁` is automatically constant-time under any refined profile
`p₂` (`p₁.Refines p₂`, e.g. `serialShiftEarlyOutMul → zkt` and `zkt → bao1x`). -/
theorem IsConstantTimeAt.of_refines {Pub Sec : Type} {cfg : Config} {p₁ p₂ : CtProfile}
    (href : p₁.Refines p₂) {exe : Executable} {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg.bits → Prop}
    (hct : IsConstantTimeAt cfg p₁ exe exit mkInit valid funcPost) :
    IsConstantTimeAt cfg p₂ exe exit mkInit valid funcPost := by
  obtain ⟨pubLeak, hexit, hpub⟩ := hct
  refine ⟨fun pub => LeakTrace.project p₂ (pubLeak pub),
    HasPubLeakAt.of_nil hexit fun pub sec hv => ?_⟩
  have hproj := eventually_stepCT_project_profile cfg href exe (mkInit pub sec) [] _
    (hpub pub sec [] hv)
  refine eventually_weaken _ _ _ _ ?_ hproj
  rintro st' ⟨k₁, hkproj, hpc, hfp, hk₁⟩
  rw [List.nil_append] at hk₁
  exact ⟨hpc, hfp, hkproj.symm.trans (congrArg (LeakTrace.project p₂) hk₁)⟩

/-- `Config.SubConfig` monotonicity preserves `IsConstantTimeAt`. -/
theorem IsConstantTimeAt.mono_config {Pub Sec : Type} {cfg₁ cfg₂ : Config}
    (hcfg : cfg₁.SubConfig cfg₂) {prof : CtProfile} {exe : Executable} {exit : Pub → Int64}
    {mkInit : Pub → Sec → MachineState cfg₁.bits}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState cfg₁.bits → Prop}
    (hct : IsConstantTimeAt cfg₁ prof exe exit mkInit valid funcPost) :
    IsConstantTimeAt cfg₂ prof exe exit
      (hcfg.bits_eq ▸ mkInit) valid (hcfg.bits_eq ▸ funcPost) := by
  have hsubCopy := hcfg
  have hx : cfg₁.xlen = cfg₂.xlen := hcfg.1
  cases cfg₁; cases cfg₂
  dsimp only at hx; subst hx
  obtain ⟨pubLeak, hexit, hpub⟩ := hct
  exact ⟨pubLeak, hexit, fun pub sec k₀ hv =>
    eventually_stepCT_mono_config hsubCopy prof exe _ _ (hpub pub sec k₀ hv)⟩

/-- Instantiation of generalized `AdmitsLeakTransformRel` (`ct.pdf` Def. 6.2) for ANY RISC-V
profile refinement `p₁.Refines p₂` with `γ := fun _ => LeakTrace.project p₂`. -/
theorem profile_refines_admitsLeakTransform {Pub : Type} (cfg : Config)
    {p₁ p₂ : CtProfile} (href : p₁.Refines p₂) (exe : Executable) :
    AdmitsLeakTransformRel (Pub := Pub)
      (fun ms Q => Eventually (stepCT cfg p₁ exe) (fun st => Q st.ms st.leak) ⟨ms, []⟩)
      (fun ms Q => Eventually (stepCT cfg p₂ exe) (fun st => Q st.ms st.leak) ⟨ms, []⟩)
      (fun _ => Eq) (fun _ => Eq) := by
  refine ⟨fun _ => LeakTrace.project p₂, fun _ ms t Q hEq h => ?_⟩
  subst hEq
  have hproj := eventually_stepCT_project_profile cfg href exe ms [] (fun st => Q st.ms st.leak) h
  refine eventually_weaken _ _ _ _ ?_ hproj
  rintro st' ⟨k₁, hkproj, hq⟩
  exact ⟨st'.ms, k₁, rfl, hq, hkproj.symm⟩

end Kraken.RISCV.CT
