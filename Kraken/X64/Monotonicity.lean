module

public import Kraken.X64.LabelSet
public import Kraken.X64.Semantics
meta import Lean.Elab.Tactic

open Kraken (Labels)

local syntax (name := unfoldOp) "unfold_op" ("at" ident)? : tactic

private meta def reduceMatchHead (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let some e' ← Lean.Meta.unfoldDefinition? e | return e
  let e'' := (← Lean.Meta.unfoldDefinition? e').getD e'
  Lean.Meta.withConfig (fun c => { c with beta := true, zeta := false, iota := true })
    (Lean.Meta.whnfCore e'')

@[local tactic unfoldOp]
private meta def evalUnfoldOp : Lean.Elab.Tactic.Tactic := fun stx =>
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (α, lhs, rhs) := (← g.getType).eq? | throwError "expected equality"
    let fvarOpt ← if stx[1].isNone then pure none else some <$> Lean.Elab.Tactic.getFVarId stx[1][1]
    let newTgt := Lean.mkApp3 (Lean.mkConst ``Eq [← Lean.Meta.getLevel α]) α
      (← reduceMatchHead lhs) (← reduceMatchHead rhs)
    let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar newTgt (← g.getTag)
    g.assign m
    let mut g' := m.mvarId!
    if let some fvarId := fvarOpt then
      if let .forallE n1 t1 (.forallE n2 t2 body bi2) bi1 ← fvarId.getType then
        if t2.isAppOfArity ``Membership.mem 5 then
          let args := t2.getAppArgs
          let t2' := Lean.mkAppN t2.getAppFn (args.set! 3 (← reduceMatchHead args[3]!))
          g' ← g'.replaceLocalDeclDefEq fvarId (.forallE n1 t1 (.forallE n2 t2' body bi2) bi1)
    Lean.Elab.Tactic.replaceMainGoal [g']

variable {L₁ L₂ : Labels} (hL : L₁ ⊆ L₂)
include hL

theorem ConstExpr.interp!_mono (e : ConstExpr) (hb : ∀ l ∈ e.usedLabels, (L₁.label? l).isSome)
    (p : Std.Rco Int64) : @ConstExpr.interp! L₁ e p = @ConstExpr.interp! L₂ e p := by
  induction e with
  | label l => exact Labels.label!_mono hL (hb l List.mem_cons_self)
  | add e1 e2 ih1 ih2 =>
    unfold_op
    rw [ih1 fun l hl => hb l (List.mem_append_left _ hl),
        ih2 fun l hl => hb l (List.mem_append_right _ hl)]
  | sub e1 e2 ih1 ih2 =>
    unfold_op
    rw [ih1 fun l hl => hb l (List.mem_append_left _ hl),
        ih2 fun l hl => hb l (List.mem_append_right _ hl)]
  | _ => rfl

theorem AddrExpr.interp_mono [AddressSize] (a : AddrExpr)
    (hb : ∀ l ∈ a.usedLabels, (L₁.label? l).isSome) (s : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp L₁ _ a s p = @AddrExpr.interp L₂ _ a s p := by
  unfold_op
  rw [ConstExpr.interp!_mono hL a.disp hb p]

theorem RegOrMem.interp_mono {w} [AddressSize] (o : RegOrMem w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @RegOrMem.interp w L₁ _ o s p ret = @RegOrMem.interp w L₂ _ o s p ret := by
  cases o with
  | reg => rfl
  | mem a =>
    exact congrArg (fun v => s.load (v.zeroExtend _) w ret)
      (AddrExpr.interp_mono hL a hb s.regs p)

theorem RegOrMem.interp_mono_k {w} [AddressSize] (o : RegOrMem w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    {k₁ k₂ : w.type → MachineData → Effects} (hk : ∀ v s, k₁ v s = k₂ v s) :
    @RegOrMem.interp w L₁ _ o s p k₁ = @RegOrMem.interp w L₂ _ o s p k₂ := by
  have heq : k₁ = k₂ := funext fun v => funext fun s => hk v s
  subst heq; exact RegOrMem.interp_mono hL o hb s p k₁

theorem AvxRegOrMem.interp_mono {w} [AddressSize] (o : AvxRegOrMem w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) (checkAlign : Bool) :
    @AvxRegOrMem.interp w L₁ _ o s p ret checkAlign =
      @AvxRegOrMem.interp w L₂ _ o s p ret checkAlign := by
  cases o with
  | avx => rfl
  | mem a =>
    exact congrArg (fun v => s.loadAvx (v.zeroExtend _) w ret checkAlign)
      (AddrExpr.interp_mono hL a hb s.regs p)

theorem AvxRegOrMem.interp64_mono {w} [AddressSize] (o : AvxRegOrMem w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : BitVec 64 → MachineData → Effects) :
    @AvxRegOrMem.interp64 w L₁ _ o s p ret = @AvxRegOrMem.interp64 w L₂ _ o s p ret := by
  cases o with
  | avx => rfl
  | mem a =>
    exact congrArg (fun v => s.load (v.zeroExtend _) .W64 ret)
      (AddrExpr.interp_mono hL a hb s.regs p)

theorem MachineData.set_mono {w} [AddressSize] (s : MachineData) (d : Dst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) :
    @MachineData.set w L₁ _ s d v p ret = @MachineData.set w L₂ _ s d v p ret := by
  cases d with
  | reg => rfl
  | mem a =>
    exact congrArg (fun x => s.store (x.zeroExtend _) v ret)
      (AddrExpr.interp_mono hL a hb s.regs p)

theorem MachineData.setAvx_mono {w} [AddressSize] (s : MachineData) (d : AvxDst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (checkAlign : Bool) :
    @MachineData.setAvx w L₁ _ s d v p ret checkAlign =
      @MachineData.setAvx w L₂ _ s d v p ret checkAlign := by
  cases d with
  | avx => rfl
  | mem a =>
    exact congrArg (fun x => s.storeAvx (x.zeroExtend _) v ret checkAlign)
      (AddrExpr.interp_mono hL a hb s.regs p)

theorem MachineData.setAvxLegacy_mono {w} [AddressSize] (s : MachineData) (d : AvxDst w)
    (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome) (v : w.type) (p : Std.Rco Int64)
    (ret : MachineData → Effects) (checkAlign : Bool) :
    @MachineData.setAvxLegacy w L₁ _ s d v p ret checkAlign =
      @MachineData.setAvxLegacy w L₂ _ s d v p ret checkAlign := by
  cases d with
  | avx => rfl
  | mem a =>
    exact congrArg (fun x => s.storeAvx (x.zeroExtend _) v ret checkAlign)
      (AddrExpr.interp_mono hL a hb s.regs p)

theorem Operand.interp_mono {w} [AddressSize] (o : Operand w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : w.type → MachineData → Effects) :
    @Operand.interp w L₁ _ o s p ret = @Operand.interp w L₂ _ o s p ret := by
  cases o with
  | regOrMem o => exact RegOrMem.interp_mono hL o hb s p ret
  | imm c =>
    exact congrArg (fun v => ret (v.toBitVec.truncate _) s) (ConstExpr.interp!_mono hL c hb p)

theorem Operand.interp_mono_k {w} [AddressSize] (o : Operand w)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    {k₁ k₂ : w.type → MachineData → Effects} (hk : ∀ v s, k₁ v s = k₂ v s) :
    @Operand.interp w L₁ _ o s p k₁ = @Operand.interp w L₂ _ o s p k₂ := by
  have heq : k₁ = k₂ := funext fun v => funext fun s => hk v s
  subst heq; exact Operand.interp_mono hL o hb s p k₁

theorem ShiftCountExpr.interp_mono (c : ShiftCountExpr)
    (hb : ∀ l ∈ c.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64) :
    @ShiftCountExpr.interp L₁ c s p = @ShiftCountExpr.interp L₂ c s p := by
  cases c with
  | cl => rfl
  | imm8 v => exact congrArg (fun x => x.toBitVec.take _) (ConstExpr.interp!_mono hL v hb p)

theorem ShiftCountExpr.interpMasked_mono (c : ShiftCountExpr)
    (hb : ∀ l ∈ c.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (w : Width) :
    @ShiftCountExpr.interpMasked L₁ c s p w = @ShiftCountExpr.interpMasked L₂ c s p w :=
  congrArg (fun x => x.toNat &&& (match w with | .W64 => 0x3f | _ => 0x1f))
    (ShiftCountExpr.interp_mono hL c hb s p)

theorem RelRegOrMem.interp_mono [AddressSize] (o : RelRegOrMem)
    (hb : ∀ l ∈ o.usedLabels, (L₁.label? l).isSome) (s : MachineData) (p : Std.Rco Int64)
    (ret : BitVec 64 → MachineData → Effects) :
    @RelRegOrMem.interp L₁ _ o s p ret = @RelRegOrMem.interp L₂ _ o s p ret := by
  cases o with
  | rel c =>
    exact congrArg (fun x => ret (p.upper + x).toBitVec s)
      (ConstExpr.interp!_mono hL c hb p)
  | reg => rfl
  | mem a =>
    exact congrArg (fun x => s.load (x.zeroExtend _) .W64 ret)
      (AddrExpr.interp_mono hL a hb s.regs p)

theorem Operation.interp_mono [address_size : AddressSize] {w} (i : Operation w)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w i p s next jmp = @Operation.interp L₂ _ w i p s next jmp := by
  cases i with
  | movs _ | stos _ | bswap _ | cld | std | cwd | ret | nop _ | nopalign _ _ | prefetch _ _ => rfl
  | jmp target | call target =>
    unfold_op at hb
    exact RelRegOrMem.interp_mono hL target hb s p _
  | push src =>
    unfold_op at hb
    exact Operand.interp_mono hL src hb s p _
  | setcc _ dst =>
    unfold_op at hb
    exact MachineData.set_mono hL s dst hb _ p next
  | cmovcc _ _ src | adcx _ src | adox _ src | mulx _ _ src | div src | idiv src
  | tzcnt _ src | lzcnt _ src | bsr _ src | popcnt _ src
  | shlx _ src _ | shrx _ src _ | sarx _ src _ =>
    unfold_op at hb
    exact RegOrMem.interp_mono hL src hb s p _
  | lea dst src =>
    unfold_op at hb
    exact congrArg (fun v => next (s.setReg dst (v.zeroExtend _)))
      (AddrExpr.interp_mono hL src hb s.regs p)
  | jcc cc target =>
    unfold_op at hb
    exact congrArg (fun x => if cc.interp s.status then jmp x s else next s)
      (Labels.label!_mono hL (hb target List.mem_cons_self))
  | mov dst src =>
    unfold_op at hb
    exact Operand.interp_mono_k hL src (fun l hl => hb l (List.mem_append_right _ hl)) s p
      fun _ s' =>
        MachineData.set_mono hL s' dst (fun l hl => hb l (List.mem_append_left _ hl)) _ p next
  | movsx dst src | movzx dst src =>
    unfold_op at hb
    exact RegOrMem.interp_mono_k hL src (fun l hl => hb l (List.mem_append_right _ hl)) s p
      fun _ s' =>
        MachineData.set_mono hL s' dst (fun l hl => hb l (List.mem_append_left _ hl)) _ p next
  | cmp a b | test a b =>
    unfold_op at hb
    exact RegOrMem.interp_mono_k hL a (fun l hl => hb l (List.mem_append_left _ hl)) s p
      fun _ s' => Operand.interp_mono hL b (fun l hl => hb l (List.mem_append_right _ hl)) s' p _
  | not dst | xchg dst _ =>
    unfold_op at hb
    exact RegOrMem.interp_mono_k hL dst hb s p fun _ s' => MachineData.set_mono hL s' dst hb _ p _
  | mul src | imul1 src =>
    unfold_op at hb
    exact RegOrMem.interp_mono hL src hb s p _
  | inc dst | dec dst | neg dst =>
    unfold_op at hb
    refine RegOrMem.interp_mono_k hL dst hb s p fun _ _ => ?_
    have hset : ∀ (s : MachineData) (v : w.type) (k : MachineData → Effects),
        @MachineData.set w L₁ _ s dst v p k = @MachineData.set w L₂ _ s dst v p k :=
      fun s v k => MachineData.set_mono hL s dst hb v p k
    simp (config := { zeta := false }) only [hset]
  | add dst src | adc dst src | sub dst src | sbb dst src =>
    unfold_op at hb
    refine Operand.interp_mono_k hL src (fun l hl => hb l (List.mem_append_right _ hl)) s p
      fun _ s' => RegOrMem.interp_mono_k hL dst (fun l hl => hb l (List.mem_append_left _ hl)) s' p
        fun _ _ => ?_
    have hset : ∀ (s : MachineData) (v : w.type) (k : MachineData → Effects),
        @MachineData.set w L₁ _ s dst v p k = @MachineData.set w L₂ _ s dst v p k :=
      fun s v k =>
        MachineData.set_mono hL s dst (fun l hl => hb l (List.mem_append_left _ hl)) v p k
    simp (config := { zeta := false }) only [hset]
  | and dst src | or dst src | xor dst src =>
    unfold_op at hb
    refine RegOrMem.interp_mono_k hL dst (fun l hl => hb l (List.mem_append_left _ hl)) s p
      fun _ s' => Operand.interp_mono_k hL src (fun l hl => hb l (List.mem_append_right _ hl)) s' p
        fun _ _ => congrArg (Kraken.Effects.undefined (α := Bool)) (funext fun _ =>
          MachineData.set_mono hL _ dst (fun l hl => hb l (List.mem_append_left _ hl)) _ p next)
  | shl dst count | shr dst count | sar dst count | shld dst _ count | shrd dst _ count
  | rol dst count | ror dst count | rcl dst count | rcr dst count =>
    unfold_op at hb
    refine RegOrMem.interp_mono_k hL dst (fun l hl => hb l (List.mem_append_left _ hl)) s p
      fun _ _ => ?_
    have hc : (fun s => @ShiftCountExpr.interpMasked L₁ count s p w) =
        (fun s => @ShiftCountExpr.interpMasked L₂ count s p w) :=
      funext fun s => ShiftCountExpr.interpMasked_mono hL count
        (fun l hl => hb l (List.mem_append_right _ hl)) s p w
    have hset : ∀ (s : MachineData) (v : w.type) (k : MachineData → Effects),
        @MachineData.set w L₁ _ s dst v p k = @MachineData.set w L₂ _ s dst v p k :=
      fun s v k =>
        MachineData.set_mono hL s dst (fun l hl => hb l (List.mem_append_left _ hl)) v p k
    simp (config := { zeta := false }) only [congrFun hc, hset]
  | btc dst src =>
    unfold_op at hb
    refine Operand.interp_mono_k hL src (fun l hl => hb l (List.mem_append_right _ hl)) s p
      fun _ s' => ?_
    have hdst : ∀ l ∈ dst.usedLabels, (L₁.label? l).isSome :=
      fun l hl => hb l (List.mem_append_left _ hl)
    have hset : ∀ (s : MachineData) (v : w.type) (k : MachineData → Effects),
        @MachineData.set w L₁ _ s dst v p k = @MachineData.set w L₂ _ s dst v p k :=
      fun s v k => MachineData.set_mono hL s dst hdst v p k
    cases dst with
    | reg _ =>
      dsimp (config := { zeta := false }) only
      exact RegOrMem.interp_mono_k hL _ hdst s' p fun _ _ => by
        simp (config := { zeta := false }) only [hset]
    | mem a =>
      cases src with
      | imm _ =>
        dsimp (config := { zeta := false }) only
        exact RegOrMem.interp_mono_k hL _ hdst s' p fun _ _ => by
          simp (config := { zeta := false }) only [hset]
      | regOrMem rm =>
        cases rm with
        | reg _ =>
          dsimp (config := { zeta := false }) only
          have ha := AddrExpr.interp_mono hL a hdst s'.regs p
          simp (config := { zeta := false }) only [ha]
        | mem _ =>
          dsimp (config := { zeta := false }) only
          exact RegOrMem.interp_mono_k hL _ hdst s' p fun _ _ => by
            simp (config := { zeta := false }) only [hset]
  | rorx _ src imm =>
    unfold_op at hb
    refine RegOrMem.interp_mono_k hL src (fun l hl => hb l (List.mem_append_left _ hl)) s p
      fun _ _ => ?_
    have hi := ConstExpr.interp!_mono hL imm (fun l hl => hb l (List.mem_append_right _ hl)) p
    simp (config := { zeta := false }) only [hi]
  | _ =>
    try cases ‹Option (Dst w)›
    all_goals
      unfold_op at hb
      try dsimp only [Option.elim] at hb
      simp (config := { zeta := false }) (disch := first
          | exact hb
          | (intro l hl; exact hb l (by first
              | exact List.mem_append_left _ hl
              | exact List.mem_append_right _ hl
              | exact List.mem_append_left _ (List.mem_append_left _ hl)
              | exact List.mem_append_left _ (List.mem_append_right _ hl)
              | exact List.mem_append_right _ (List.mem_append_left _ hl)
              | exact List.mem_append_right _ (List.mem_append_right _ hl)))) only
        [RegOrMem.interp_mono hL, Operand.interp_mono hL, MachineData.set_mono hL]

theorem AvxOperation.interp_mono [address_size : AddressSize] {w} (i : AvxOperation w)
    (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    @AvxOperation.interp L₁ _ w i p s next = @AvxOperation.interp L₂ _ w i p s next := by
  cases i with
  | vmovq _ _ | vzeroupper => rfl
  | vmovIn _ _ src | vcvtsi2sd _ _ _ src =>
    unfold_op at hb
    exact RegOrMem.interp_mono hL src hb s p _
  | vmovOut _ dst _ =>
    unfold_op at hb
    exact MachineData.set_mono hL s dst hb _ p next
  | vaddsd _ _ src | vsubsd _ _ src | vmulsd _ _ src | vdivsd _ _ src | vsqrtsd _ _ src
  | vfmadd231sd _ _ src | vucomisd _ src | vcvttsd2si _ _ src | vbroadcastsd _ src =>
    unfold_op at hb
    exact AvxRegOrMem.interp64_mono hL src hb s p _
  | vpand _ _ src | vpxor _ _ src | vpcmpeqd _ _ src | vaddpd _ _ src | vsubpd _ _ src
  | vmulpd _ _ src | vfmadd231pd _ _ src | vunpcklpd _ _ src | vunpckhpd _ _ src
  | vpandq _ _ src | vpxorq _ _ src =>
    unfold_op at hb
    exact AvxRegOrMem.interp_mono hL src hb s p _ _
  | vcvtps2pd _ src =>
    unfold_op at hb
    cases w with
    | W128 => exact AvxRegOrMem.interp64_mono hL src hb s p _
    | W256 | W512 => exact AvxRegOrMem.interp_mono hL src hb s p _ _
  | _ =>
    unfold_op at hb
    simp (config := { zeta := false }) (disch := first
        | exact hb
        | exact fun (l : Label) hl => hb l (List.mem_append_left _ hl)
        | exact fun (l : Label) hl => hb l (List.mem_append_right _ hl)
        | exact fun (l : Label) hl => hb l (List.mem_append_left _ (List.mem_append_left _ hl))
        | exact fun (l : Label) hl => hb l (List.mem_append_left _ (List.mem_append_right _ hl))
        | exact fun (l : Label) hl => hb l (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ hl)))
        | exact fun (l : Label) hl => hb l (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ hl)))
        | exact fun (l : Label) hl => hb l (List.mem_append_left _
            (List.mem_append_right _ hl))) only
      [ConstExpr.interp!_mono hL, AvxRegOrMem.interp_mono hL,
       MachineData.setAvx_mono hL, MachineData.setAvxLegacy_mono hL]

theorem Instr.interp_mono (i : Instr) (hb : ∀ l ∈ i.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Instr.interp L₁ i s p next jmp = @Instr.interp L₂ i s p next jmp := by
  cases i with
  | regular a _ op =>
    exact congrArg (Kraken.Effects.require_exec_access p)
      (funext fun _ => Operation.interp_mono hL (address_size := ⟨a⟩) op hb p s next jmp)
  | avx a _ op =>
    exact congrArg (Kraken.Effects.require_exec_access p)
      (funext fun _ => AvxOperation.interp_mono hL (address_size := ⟨a⟩) op hb p s next)

theorem Directive.interp_mono (d : Directive) (hb : ∀ l ∈ d.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Directive.interp L₁ d s p next jmp = @Directive.interp L₂ d s p next jmp := by
  cases d with
  | instr i => exact Instr.interp_mono hL i hb s p next jmp
  | word n _ => cases n <;> rfl
  | _ => rfl

public
theorem Directives.interp_mono (ds : List (Kraken.Sized Directive))
    (hb : ∀ c ∈ ds, ∀ l ∈ c.directive.usedLabels, (L₁.label? l).isSome)
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects) :
    @Directives.interp L₁ ds s pc ret = @Directives.interp L₂ ds s pc ret := by
  induction ds generalizing s pc with
  | nil => rfl
  | cons c ds ih =>
    let pc' := pc + Int64.ofNat c.size
    have hd := Directive.interp_mono hL c.directive (hb c List.mem_cons_self) s
      ⟨pc, pc'⟩ (fun s' => @Directives.interp L₁ ds s' pc' ret) ret
    have htl : (fun s' => @Directives.interp L₁ ds s' pc' ret) =
        (fun s' => @Directives.interp L₂ ds s' pc' ret) :=
      funext fun s' => ih (fun c' hc' => hb c' (List.mem_cons_of_mem _ hc')) s' pc'
    exact Eq.trans hd (congrArg (fun k => @Directive.interp L₂ c.directive s ⟨pc, pc'⟩ k ret) htl)
