module

public import Kraken.OmniSemantics
public import Kraken.RISCV.LabelSet
public import Kraken.RISCV.Semantics

@[expose] public section

namespace Kraken.RISCV

open Kraken (Labels)

/-! ## Label Monotonicity -/

section LabelMono

variable {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
include hL

theorem ConstExpr.interp!_mono (e : ConstExpr) (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome)
    (p : Std.Rco Int64) : @ConstExpr.interp! L₁ e p = @ConstExpr.interp! L₂ e p := by
  induction e with
  | label l => exact Labels.label!_mono hL (hb l List.mem_cons_self)
  | add e1 e2 ih1 ih2 | sub e1 e2 ih1 ih2 =>
    simp only [usedLabels, List.mem_append] at hb
    simp only [interp!, ih1 fun l hl => hb l (.inl hl), ih2 fun l hl => hb l (.inr hl)]
  | hi20 e ih | lo12 e ih =>
    simp only [interp!, ih hb]
  | _ => rfl

theorem ConstExpr.evalBranchTarget_mono (e : ConstExpr)
    (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) :
    @ConstExpr.evalBranchTarget L₁ e p = @ConstExpr.evalBranchTarget L₂ e p := by
  cases e with
  | int64 => rfl
  | _ => simp only [evalBranchTarget, ConstExpr.interp!_mono hL _ hb]

theorem MemExpr.eval_mono {w : Nat} (m : MemExpr)
    (hb : ∀ l ∈ m.usedLabels, (L₁.label? l).isSome) (regs : RegFile w) (p : Std.Rco Int64) :
    @MemExpr.eval L₁ w m regs p = @MemExpr.eval L₂ w m regs p := by
  simp only [MemExpr.eval, ConstExpr.interp!_mono hL m.offset hb]

theorem Operation.interp_mono (cfg : Config) (i : Operation)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64)
    (s : MachineData cfg.bits)
    (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) :
    @Operation.interp L₁ cfg i p s next jmp = @Operation.interp L₂ cfg i p s next jmp := by
  cases i with
  | LUI _ imm | AUIPC _ imm | JALR _ _ imm
  | ADDI _ _ imm | SLTI _ _ imm | SLTIU _ _ imm | XORI _ _ imm | ORI _ _ imm | ANDI _ _ imm
  | ADDIW _ _ imm =>
    dsimp only [Operation.interp]; rw [ConstExpr.interp!_mono hL imm hb]
  | JAL _ target | BEQ _ _ target | BNE _ _ target | BLT _ _ target | BGE _ _ target
  | BLTU _ _ target | BGEU _ _ target =>
    dsimp only [Operation.interp]; rw [ConstExpr.evalBranchTarget_mono hL target hb]
  | LB _ m | LH _ m | LW _ m | LD _ m | LBU _ m | LHU _ m | LWU _ m
  | SB _ m | SH _ m | SW _ m | SD _ m =>
    dsimp only [Operation.interp]; rw [MemExpr.eval_mono hL m hb]
  | _ => rfl

theorem Instr.interp_mono (cfg : Config) (i : Instr)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome)
    (s : MachineData cfg.bits) (p : Std.Rco Int64)
    (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) :
    @Instr.interp L₁ cfg i s p next jmp = @Instr.interp L₂ cfg i s p next jmp := by
  simp only [Instr.interp, Operation.interp_mono hL cfg i.op hb]

theorem Directive.interp_mono (cfg : Config) (d : Directive)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome)
    (s : MachineData cfg.bits) (p : Std.Rco Int64)
    (next : MachineData cfg.bits → Effects cfg.bits)
    (jmp : Int64 → MachineData cfg.bits → Effects cfg.bits) :
    @Directive.interp L₁ cfg d s p next jmp = @Directive.interp L₂ cfg d s p next jmp := by
  cases d with
  | instr i => exact Instr.interp_mono hL cfg i hb s p next jmp
  | word n _ => cases n <;> rfl
  | _ => rfl

theorem Directives.interp_mono (cfg : Config) (ds : List (Kraken.Sized Directive))
    (hb : ∀ c ∈ ds, ∀ l ∈ c.directive.usedLabels, (L₁.label? l).isSome)
    (s : MachineData cfg.bits) (pc : Int64)
    (ret : Int64 → MachineData cfg.bits → Effects cfg.bits) :
    @Directives.interp L₁ cfg ds s pc ret = @Directives.interp L₂ cfg ds s pc ret := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    simp only [Directives.interp,
      Directive.interp_mono hL cfg c.directive (hb c List.mem_cons_self),
      fun s pc => ih (fun c hc => hb c (List.mem_cons_of_mem _ hc)) s pc]

end LabelMono

/-! ## Config Monotonicity -/

private theorem ite_all_mono {w : Nat} {c : Prop} [Decidable c]
    {a₁ a₂ b₁ b₂ : Effects w} {post : MachineState w → Prop}
    (h : (if c then a₁ else b₁).All post)
    (ha : c → a₁.All post → a₂.All post) (hb : ¬ c → b₁.All post → b₂.All post) :
    (if c then a₂ else b₂).All post := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    exact ha hc h
  · simp only [hc, ↓reduceIte] at h ⊢
    exact hb hc h

private theorem MachineData.load_all_mono {w : Nat} (s : MachineData w) (addr : BitVec w)
    (mw : MemWidth) {ret₁ ret₂ : mw.type → MachineData w → Effects w}
    {post : MachineState w → Prop}
    (hret : ∀ v s', (ret₁ v s').All post → (ret₂ v s').All post)
    (h : (s.load addr mw ret₁).All post) :
    (s.load addr mw ret₂).All post := by
  unfold MachineData.load at h ⊢
  refine ite_all_mono h (fun _ h => False.elim h) (fun _ h => ?_)
  simp only [Kraken.Effects.All_require_read_access] at h ⊢
  cases hm : Mem.loadInt s.dmem addr mw.bytes <;> simp only [hm] at h ⊢
  · cases h
  · exact hret _ _ h

private theorem MachineData.store_all_mono {w : Nat} (s : MachineData w) (addr : BitVec w)
    {mw : MemWidth} (v : mw.type) {ret₁ ret₂ : MachineData w → Effects w}
    {post : MachineState w → Prop}
    (hret : ∀ s', (ret₁ s').All post → (ret₂ s').All post)
    (h : (s.store addr v ret₁).All post) :
    (s.store addr v ret₂).All post := by
  unfold MachineData.store at h ⊢
  refine ite_all_mono h (fun _ h => False.elim h) (fun _ h => ?_)
  simp only [Kraken.Effects.All_require_write_access] at h ⊢
  cases hm : Mem.loadInt s.dmem addr mw.bytes <;> simp only [hm] at h ⊢
  · cases h
  · exact hret _ h

private theorem evalWordOp_all_mono (cfg : Config) (f : BitVec 32 → BitVec 32 → BitVec 32)
    (rd rs1 rs2 : Reg) (s : MachineData cfg.bits)
    {next₁ next₂ : MachineData cfg.bits → Effects cfg.bits}
    {post : MachineState cfg.bits → Prop}
    (hnext : ∀ s', (next₁ s').All post → (next₂ s').All post)
    (h : (evalWordOp cfg f rd rs1 rs2 s next₁).All post) :
    (evalWordOp cfg f rd rs1 rs2 s next₂).All post := by
  rcases cfg with ⟨x, m, c, a, z, priv, cf, zbb, zba, zbs, zbkb, zbkc, zic⟩
  cases x
  · cases h
  · exact hnext _ h

private theorem match_bool_all_mono {w : Nat} (b : Bool)
    {a₁ a₂ b₁ b₂ : Effects w} {post : MachineState w → Prop}
    (h : (match b with | false => a₁ | true => b₁).All post)
    (ha : b = false → a₁.All post → a₂.All post)
    (hb : b = true → b₁.All post → b₂.All post) :
    (match b with | false => a₂ | true => b₂).All post := by
  cases b
  · exact ha rfl h
  · exact hb rfl h

theorem Operation.interp_all_mono [Labels] (cfg : Config) (op : Operation)
    (p : Std.Rco Int64) (s : MachineData cfg.bits)
    {next₁ next₂ : MachineData cfg.bits → Effects cfg.bits}
    {jmp₁ jmp₂ : Int64 → MachineData cfg.bits → Effects cfg.bits}
    {post : MachineState cfg.bits → Prop}
    (hnext : ∀ s', (next₁ s').All post → (next₂ s').All post)
    (hjmp : ∀ a s', (jmp₁ a s').All post → (jmp₂ a s').All post)
    (h : (op.interp cfg p s next₁ jmp₁).All post) :
    (op.interp cfg p s next₂ jmp₂).All post := by
  rcases cfg with ⟨x, m, c, a, z, priv, cf, zbb, zba, zbs, zbkb, zbkc, zic⟩
  cases op <;> dsimp only [Operation.interp, MachineData.setReg] at h ⊢
  all_goals first
    | exact hnext _ h
    | exact hjmp _ _ h
    | cases h
    | exact ite_all_mono h (fun _ => hjmp _ _) (fun _ => hnext _)
    | exact match_bool_all_mono _ h (fun _ h => False.elim h) (fun _ => hnext _)
    | exact match_bool_all_mono _ h (fun _ h => False.elim h) (fun _ => evalWordOp_all_mono _ _ _ _ _ _ hnext)
    | exact match_bool_all_mono _ h (fun _ h => False.elim h)
        (fun _ h => match_bool_all_mono _ h (fun _ h => False.elim h) (fun _ => hnext _))
    | exact MachineData.load_all_mono _ _ _ (fun _ _ => hnext _) h
    | exact MachineData.store_all_mono _ _ _ hnext h
    | exact evalWordOp_all_mono _ _ _ _ _ _ hnext h
    | (cases c with
        | true => exact hjmp _ _ h
        | false => exact ite_all_mono h (fun _ h => False.elim h) (fun _ => hjmp _ _))
    | (cases x with
        | RV32 => cases h
        | RV64 => first
            | exact hnext _ h
            | exact MachineData.load_all_mono _ _ _ (fun _ _ => hnext _) h
            | exact MachineData.store_all_mono _ _ _ hnext h
            | exact match_bool_all_mono _ h (fun _ h => False.elim h) (fun _ => hnext _))
    | (cases a with
        | false => cases h
        | true => first
            | exact MachineData.load_all_mono _ _ _ (fun _ _ => hnext _) h
            | exact MachineData.load_all_mono _ _ _ (fun _ _ => MachineData.store_all_mono _ _ _ (fun _ => hnext _)) h
            | exact ite_all_mono h (fun _ h => False.elim h) (fun _ h =>
                ite_all_mono h (fun _ h => MachineData.store_all_mono _ _ _ (fun _ => hnext _) h) (fun _ => hnext _)))
    | (cases z with
        | false => cases h
        | true => exact match_bool_all_mono _ h (fun _ h => False.elim h) (fun _ => hnext _))
    | (cases priv with
        | U => cases h
        | M => first
            | exact hjmp _ _ h
            | exact hnext _ h
            | exact ite_all_mono h (fun _ h => False.elim h) (fun _ => hjmp _ _))
    | (cases cf with
        | false => cases h
        | true => exact hnext _ h)
    | exact match_bool_all_mono _ h (fun _ h => False.elim h)
        (fun _ h => by cases x with | RV32 => exact hnext _ h | RV64 => cases h)

private theorem Directive.interp_all_mono [Labels] (cfg : Config) (d : Directive)
    (s : MachineData cfg.bits) (p : Std.Rco Int64)
    {next₁ next₂ : MachineData cfg.bits → Effects cfg.bits}
    {jmp₁ jmp₂ : Int64 → MachineData cfg.bits → Effects cfg.bits}
    {post : MachineState cfg.bits → Prop}
    (hnext : ∀ s', (next₁ s').All post → (next₂ s').All post)
    (hjmp : ∀ a s', (jmp₁ a s').All post → (jmp₂ a s').All post)
    (h : (d.interp cfg s p next₁ jmp₁).All post) :
    (d.interp cfg s p next₂ jmp₂).All post := by
  cases d with
  | label _ => exact hnext _ h
  | instr i => exact Operation.interp_all_mono cfg i.op p s hnext hjmp h
  | byteArray bs =>
    exact ite_all_mono h (fun _ => hnext _) (fun _ h => False.elim h)
  | word n _ =>
    cases n with
    | zero => exact hnext _ h
    | succ _ => cases h
  | align _ pad =>
    refine ite_all_mono h (fun _ => hnext _) fun _ h =>
      ite_all_mono h (fun _ => hnext _) fun _ h => by cases pad <;> exact False.elim h
  | nop _ => exact hnext _ h
  | nops _ => exact ite_all_mono h (fun _ => hnext _) (fun _ => hnext _)

private theorem csrAccessible_mono {p₁ p₂ : PrivMode} (hp : p₁ = .M → p₂ = .M) (csr : BitVec 12)
    (isWrite : Bool) (h : csrAccessible p₁ csr isWrite = true) :
    csrAccessible p₂ csr isWrite = true := by
  unfold csrAccessible at h ⊢
  cases p₁ with
  | U =>
    cases p₂ with
    | U => exact h
    | M => simp only [Bool.and_eq_true, Bool.and_true] at h ⊢; exact h.1
  | M => rw [hp rfl]; exact h

theorem Operation.interp_mono_config [Labels] {cfg₁ cfg₂ : Config} (hcfg : cfg₁.SubConfig cfg₂)
    (op : Operation) (p : Std.Rco Int64)
    (s : MachineData cfg₁.bits)
    (next : MachineData cfg₁.bits → Effects cfg₁.bits)
    (jmp : Int64 → MachineData cfg₁.bits → Effects cfg₁.bits)
    (post : MachineState cfg₁.bits → Prop)
    (h : (op.interp cfg₁ p s next jmp).All post) :
    (op.interp cfg₂ p (hcfg.bits_eq ▸ s) (hcfg.bits_eq ▸ next) (hcfg.bits_eq ▸ jmp)).All
      (hcfg.bits_eq ▸ post) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  obtain ⟨hx, hm, hc, ha, hz, hp, hcf, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩ := hcfg
  dsimp only at hx hm hc ha hz hp hcf hzbb hzba hzbs hzbkb hzbkc hzic
  cases hx
  cases op <;> first
    | exact h
    | (cases m₁ with
       | false => cases h
       | true => have hm₂ := hm rfl; subst hm₂; exact h)
    | (cases a₁ with
       | false => cases h
       | true => have ha₂ := ha rfl; subst ha₂; exact h)
    | (cases cf₁ with
       | false => cases h
       | true => have hcf₂ := hcf rfl; subst hcf₂; exact h)
    | (cases p₁ with
       | U => cases h
       | M =>
         obtain ⟨hp₂, hc_m⟩ := hp rfl
         subst hp₂; subst hc_m; exact h)
    | (cases z₁ with
       | false => cases h
       | true =>
         have hz₂ : z₂ = true := hz rfl
         subst hz₂
         dsimp only [Config.SubConfig.bits_eq, Operation.interp] at h ⊢
         generalize hacc : csrAccessible p₁ _ _ = acc at h
         cases acc with
         | false => cases h
         | true =>
           rw [csrAccessible_mono (fun h => (hp h).1) _ _ hacc]
           exact h)
    | (cases zbb₁ with
       | false => cases h
       | true =>
         have hz₂ : zbb₂ = true := hzbb rfl
         subst hz₂; exact h)
    | (cases zba₁ with
       | false => cases h
       | true =>
         have hz₂ : zba₂ = true := hzba rfl
         subst hz₂; exact h)
    | (cases zbs₁ with
       | false => cases h
       | true =>
         have hz₂ : zbs₂ = true := hzbs rfl
         subst hz₂; exact h)
    | (cases zbkb₁ with
       | false => cases h
       | true =>
         have hz₂ : zbkb₂ = true := hzbkb rfl
         subst hz₂; exact h)
    | (cases zbkc₁ with
       | false => cases h
       | true =>
         have hz₂ : zbkc₂ = true := hzbkc rfl
         subst hz₂; exact h)
    | (cases zic₁ with
       | false => cases h
       | true =>
         have hz₂ : zic₂ = true := hzic rfl
         subst hz₂; exact h)
    | (cases zbb₁ with
       | true =>
         have hz₂ : zbb₂ = true := hzbb rfl
         subst hz₂; exact h
       | false =>
         cases zbkb₁ with
         | false => cases h
         | true =>
           have hk₂ : zbkb₂ = true := hzbkb rfl
           subst hk₂; cases zbb₂ <;> exact h)
    | (cases c₁ with
       | true =>
         have hc₂ : c₂ = true := hc rfl
         subst hc₂; exact h
       | false =>
         cases c₂ with
         | false => exact h
         | true =>
           dsimp only [Operation.interp] at h ⊢
           split at h
           · cases h
           · exact h)

theorem Instr.interp_mono_config [Labels] {cfg₁ cfg₂ : Config} (hcfg : cfg₁.SubConfig cfg₂)
    (i : Instr) (s : MachineData cfg₁.bits) (p : Std.Rco Int64)
    (next : MachineData cfg₁.bits → Effects cfg₁.bits)
    (jmp : Int64 → MachineData cfg₁.bits → Effects cfg₁.bits)
    (post : MachineState cfg₁.bits → Prop)
    (h : (i.interp cfg₁ s p next jmp).All post) :
    (i.interp cfg₂ (hcfg.bits_eq ▸ s) p (hcfg.bits_eq ▸ next) (hcfg.bits_eq ▸ jmp)).All
      (hcfg.bits_eq ▸ post) :=
  Operation.interp_mono_config hcfg i.op p s next jmp post h

theorem Directive.interp_mono_config [Labels] {cfg₁ cfg₂ : Config} (hcfg : cfg₁.SubConfig cfg₂)
    (d : Directive) (s : MachineData cfg₁.bits) (p : Std.Rco Int64)
    (next : MachineData cfg₁.bits → Effects cfg₁.bits)
    (jmp : Int64 → MachineData cfg₁.bits → Effects cfg₁.bits)
    (post : MachineState cfg₁.bits → Prop)
    (h : (d.interp cfg₁ s p next jmp).All post) :
    (d.interp cfg₂ (hcfg.bits_eq ▸ s) p (hcfg.bits_eq ▸ next) (hcfg.bits_eq ▸ jmp)).All
      (hcfg.bits_eq ▸ post) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  obtain ⟨hx, hm, hc, ha, hz, hp, hcf, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩ := hcfg
  dsimp only at hx hm hc ha hz hp hcf hzbb hzba hzbs hzbkb hzbkc hzic
  cases hx
  cases d with
  | instr i =>
    exact Instr.interp_mono_config
      (cfg₁ := ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩)
      (cfg₂ := ⟨x₁, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩)
      ⟨rfl, hm, hc, ha, hz, hp, hcf, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩
      i s p next jmp post h
  | label _ => exact h
  | byteArray _ => exact h
  | word n _ => cases n <;> exact h
  | align _ _ | nop _ | nops _ => exact h

theorem Directives.interp_mono_config [Labels] {cfg₁ cfg₂ : Config} (hcfg : cfg₁.SubConfig cfg₂)
    (ds : List (Kraken.Sized Directive)) (s : MachineData cfg₁.bits) (pc : Int64)
    (ret : Int64 → MachineData cfg₁.bits → Effects cfg₁.bits)
    (post : MachineState cfg₁.bits → Prop)
    (h : (Directives.interp cfg₁ ds s pc ret).All post) :
    (Directives.interp cfg₂ ds (hcfg.bits_eq ▸ s) pc (hcfg.bits_eq ▸ ret)).All
      (hcfg.bits_eq ▸ post) := by
  rcases cfg₁ with ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩
  rcases cfg₂ with ⟨x₂, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩
  obtain ⟨hx, hm, hc, ha, hz, hp, hcf, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩ := hcfg
  dsimp only at hx hm hc ha hz hp hcf hzbb hzba hzbs hzbkb hzbkc hzic
  cases hx
  induction ds generalizing s pc with
  | nil => exact h
  | cons c ds ih =>
    dsimp only [Directives.interp] at h ⊢
    exact Directive.interp_all_mono
      ⟨x₁, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩ c.directive s _
      (fun s' hs' => ih _ s' hs') (fun _ _ => id)
      (Directive.interp_mono_config
        (cfg₁ := ⟨x₁, m₁, c₁, a₁, z₁, p₁, cf₁, zbb₁, zba₁, zbs₁, zbkb₁, zbkc₁, zic₁⟩)
        (cfg₂ := ⟨x₁, m₂, c₂, a₂, z₂, p₂, cf₂, zbb₂, zba₂, zbs₂, zbkb₂, zbkc₂, zic₂⟩)
        ⟨rfl, hm, hc, ha, hz, hp, hcf, hzbb, hzba, hzbs, hzbkb, hzbkc, hzic⟩
        c.directive s _ _ _ post h)

end Kraken.RISCV
