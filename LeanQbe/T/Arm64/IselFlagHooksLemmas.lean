module

public import LeanQbe.T.Arm64.IselLemmas3

/-!
# AArch64 Flag-Reuse & `jnzGprInv?` Specification Proofs (`Arm64.IselFlagHooksLemmas`)

Verifies the 5 flag-reuse and branch-inversion contracts on `LeanQbe.T.Arm64.armGpr`:
* `armJnzGprInv_noLab` & `armJnzGprInv_spec`: `TBZ`/`TBNZ w_r, #0, l` (including `.SP` via `.X16`).
* `armBoolFlagOut_spec`: `.copy .bool` and `.not .bool` from `.flag` preserve NZCV across `CSET`.
* `armCmpFlagsOut_spec`: integer comparisons produce full `FlagCmpOk ... false` flags in the exact
  operand order reported by `armCmpFlagsOut`.
* `armTestOp_boolFlag_spec` & `armTestMem_boolFlag_spec`: `ANDS` bit-tests leave `.eq`/`.ne` flags.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

private theorem none_ne_some {α : Type} {x : α} {P : Prop} (h : (none : Option α) = some x) : P :=
  nomatch h
private theorem some_ne_none {α : Type} {x : α} {P : Prop} (h : some x = (none : Option α)) : P :=
  nomatch h
private theorem bool_getLsbD_zero' {v : BitVec 64} {b : Bool}
    (hb : GprHolds v .bool b) : (v.setWidth 32).getLsbD 0 = b := by
  simp only [GprHolds] at hb
  have h0 : (v.setWidth 32).getLsbD 0 = (v.setWidth 8).getLsbD 0 := by simp
  rw [h0, hb]; cases b <;> decide
/-- Label-freedom of `armJnzGprInv`. -/
theorem armJnzGprInv_noLab (r : Reg) (inv : Bool) (tgt l : Sym) :
    Kraken.Directive.label l ∉ (armJnzGprInv r inv tgt).1 := emitClean_noLab _ l

/-- Soundness specification matching `GprTarget.jnzGprInv_spec` for `armGpr`. -/
theorem armJnzGprInv_spec {fn : Reg → Bool → Sym → List Directive × FlagMask}
    {h : Host} {k j : Nat} {r : Reg} {inv : Bool} {l : Sym} {b : Bool}
    {s : MachineData} {post : MachineState → Prop}
    (hfn : armGpr.jnzGprInv? = some fn)
    (hc : (fn r inv l).1.IsInfixAt (armMach.prog h) k)
    (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (_ : r ∉ armScratch) (hb : GprHolds (armMach.getGpr s r) .bool b)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] (fn r inv l).2 →
      s'.dmem = s.dmem →
      ((if inv then !b else b) = true → armMach.Run h j s' post) ∧
      ((if inv then !b else b) = false → armMach.Run h (k + (fn r inv l).1.length) s' post)) :
    armMach.Run h k s post := by
  cases hfn
  letI := h
  have hl' : Kraken.Labels.label! l = Host.addrOf j := hl
  have stepBr : ∀ {k' : Nat} {x : XReg} {s' : MachineData} {post' : MachineState → Prop},
      [Kraken.Directive.instr (armJnzBit0I inv x l)].IsInfixAt Host.prog k' →
      ((s'.regs.getXReg x).toBitVec.setWidth 32).getLsbD 0 = b →
      ((if inv then !b else b) = true → armMach.Run h j s' post') →
      ((if inv then !b else b) = false → armMach.Run h (k' + 1) s' post') →
      armMach.Run h k' s' post' := by
    intro k' x s' post' hinf hxbit ht hf
    cases inv
    · refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hinf) ?_
      cases b <;>
        simp only [armJnzBit0I, armIselInsI, t_step_simp, hxbit] at ht hf ⊢
      · exact hf rfl
      · rw [hl']; exact ht rfl
    · refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hinf) ?_
      cases b <;>
        simp only [armJnzBit0I, armIselInsI, t_step_simp, hxbit] at ht hf ⊢
      · rw [hl']; exact ht rfl
      · exact hf rfl
  cases r with
  | reg x =>
    have hc' : [Kraken.Directive.instr (armJnzBit0I inv x l)].IsInfixAt Host.prog k := by
      simpa [armJnzGprInv, armJnzGprInvIns, emitClean] using hc
    have hrun := hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
    have hlen : (armJnzGprInv (.reg x) inv l).1.length = 1 := rfl
    rw [hlen] at hrun
    exact stepBr hc' (bool_getLsbD_zero' (by simpa [armMach, get_reg] using hb)) hrun.1 hrun.2
  | SP =>
    have hc' : ([armMovToX .X16 .SP] ++
        [Kraken.Directive.instr (armJnzBit0I inv .X16 l)]).IsInfixAt Host.prog k := by
      simpa [armJnzGprInv, armJnzGprInvIns, emitClean] using hc
    have hpair := hc'.append
    have hrun1 : @Program.wp h [armMovToX .X16 .SP] (fun s' => s' = wr s .X16 (get s .SP))
        (fun _ _ => False) s := armMovToX_wp .X16 .SP s
    refine eventually_trans _ _ _ _ (hrun1 k hpair.1) ?_
    rintro ⟨s₁, a⟩ (⟨ha, rfl⟩ | hf)
    · dsimp only at ha; subst ha
      have hbit : (((wr s .X16 (get s .SP)).regs.getXReg .X16).toBitVec.setWidth 32).getLsbD 0 =
          b := by
        rw [← get_reg, get_wr_same]; exact bool_getLsbD_zero' hb
      have hfr : armMach.Frame armCondReads s (wr s .X16 (get s .SP)) armScratch []
          (armJnzGprInv .SP inv l).2 :=
        frame_wr .X16 (get s .SP) List.mem_cons_self maskNone
      have hrun := hk _ hfr rfl
      have hlen : (armJnzGprInv .SP inv l).1.length = 2 := rfl
      rw [show armMach.Run h (k + (armJnzGprInv .SP inv l).1.length)
            (wr s .X16 (get s .SP)) post =
          armMach.Run h (k + 1 + 1) (wr s .X16 (get s .SP)) post from by
        rw [hlen]] at hrun
      exact stepBr hpair.2 hbit hrun.1 hrun.2
    · exact False.elim hf

private theorem armBoolFlagOut_elim {sig : List Ty} {code : OpCode sig [.bool]}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {pd : PDst Reg Empty ArmCond .bool} {cnd : ArmCond}
    (hfl : armBoolFlagOut code pas pd = some cnd)
    {Q : ∀ {sig}, OpCode sig [.bool] → Tup (PArg Reg Empty ArmCond) sig →
      PDst Reg Empty ArmCond .bool → ArmCond → Prop}
    (hcopy : ∀ cf d, Q (.copy .bool) (.flag cf, ()) (.gpr (.reg d)) cf)
    (hnot : ∀ cf d, Q (.not .bool) (.flag cf, ()) (.gpr (.reg d)) (armNegCond cf)) :
    Q code pas pd cnd := by
  cases pd with
  | vec v => exact v.elim
  | flag _ => delta armBoolFlagOut at hfl; cases hfl
  | gpr r => cases r with
    | SP => delta armBoolFlagOut at hfl; cases hfl
    | reg d =>
      cases code with
      | copy =>
        rcases pas with ⟨pa, ⟨⟩⟩
        cases pa with
        | gpr _ | imm _ => cases hfl
        | vec v => exact v.elim
        | flag cf => cases hfl; exact hcopy cnd d
      | not =>
        rcases pas with ⟨pa, ⟨⟩⟩
        cases pa with
        | gpr _ | imm _ => cases hfl
        | vec v => exact v.elim
        | flag cf => cases hfl; exact hnot cf d
      | _ => cases hfl

/-- Flag-preservation specification matching `GprTarget.op_boolFlag_spec` for `armGpr`. -/
theorem armBoolFlagOut_spec {h : Host} {k : Nat} {sig : List Ty}
    {code : OpCode sig [.bool]} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {pd : PDst Reg Empty ArmCond .bool} {cnd : ArmCond} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {vs : Tup Val sig} {P : Tup Val [.bool] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hfl : armGpr.boolFlagOut? code pas pd = some cnd)
    (hc0 : armGpr.op code pas (pd, ()) vh = some (c, clob))
    (_hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch)
    (_hdst : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hvs : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armGpr.condReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => (∃ b : Bool, P (b, ()) ∧ armMach.PDstHolds s' .bool pd b ∧
          armMach.evalCond s' cnd = b) ∧
        armMach.mem s' = armMach.mem s) post := by
  exact armBoolFlagOut_elim (Q := fun {sig'} code' pas' pd' cnd' =>
      ∀ (vs' : Tup Val sig'), emitCleanPair (armOpIns code' pas' (pd', ()) vh) = some (c, clob) →
        TRel (armMach.PArgHolds s) pas' vs' → code'.wp vs' P →
        armMach.FallsTo armGpr.condReads h k c (pd'.gprs ++ armScratch) [] clob s
          (fun s' => (∃ b : Bool, P (b, ()) ∧ armMach.PDstHolds s' .bool pd' b ∧
              armMach.evalCond s' cnd' = b) ∧
            armMach.mem s' = armMach.mem s) post) hfl
    (fun cf d vs' hc0' hvs' hwp' => by
      obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0'; rcases vs' with ⟨va, ⟨⟩⟩
      delta armOpIns armBoolOpIns at hc; dsimp only at hc
      rcases Option.some.inj hc with ⟨rfl, rfl⟩
      have hcond : cf.interp s.status = va := trel1_inv hvs'
      dsimp only [OpCode.wp] at hwp'
      refine armFallsTo_of_wp ?_; rw [emitClean_cons, emitClean_nil]
      refine armWp_mono (armCset64_wp d cf s) fun s' hEq => ?_; subst hEq
      refine ⟨⟨⟨va, hwp', ?_, hcond⟩, rfl⟩, frame_wr d _ List.mem_cons_self maskNone⟩
      delta Machine.PDstHolds GprHolds; dsimp only; rw [get_wr_same, hcond]; cases va <;> rfl)
    (fun cf d vs' hc0' hvs' hwp' => by
      obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0'; rcases vs' with ⟨va, ⟨⟩⟩
      delta armOpIns armBoolOpIns at hc; dsimp only at hc
      rcases Option.some.inj hc with ⟨rfl, rfl⟩
      have hneg : (armNegCond cf).interp s.status = !va :=
        (armNegCond_interp cf s.status).trans (congrArg (!·) (trel1_inv hvs'))
      dsimp only [OpCode.wp, lift1] at hwp'
      refine armFallsTo_of_wp ?_; rw [emitClean_cons, emitClean_nil]
      refine armWp_mono (armCset64_wp d (armNegCond cf) s) fun s' hEq => ?_; subst hEq
      refine ⟨⟨⟨!va, hwp', ?_, hneg⟩, rfl⟩, frame_wr d _ List.mem_cons_self maskNone⟩
      delta Machine.PDstHolds GprHolds; dsimp only; rw [get_wr_same, hneg]; cases va <;> rfl)
    vs hc0 hvs hwp

/-- Compare-flags preservation specification matching `GprTarget.op_cmpFlags_spec` for `armGpr`. -/
theorem armCmpFlagsOut_spec {h : Host} {k : Nat} {co : CmpOp} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {pd : PDst Reg Empty ArmCond .bool}
    {lhsFirst : Bool} {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hfl : armGpr.cmpFlagsOut? co n pa pb pd = some lhsFirst)
    (hc0 : armGpr.op (.cmp co (.bits n) .bool rfl) (pa, pb, ()) (pd, ()) vh = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ armScratch)
    (hdst : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    armMach.FallsTo armGpr.condReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        FlagCmpOk armMach armGpr s' (if lhsFirst then va else vb) (if lhsFirst then vb else va)
          false ∧
        armMach.mem s' = armMach.mem s) post := by
  change armCmpFlagsOut co n pa pb pd = some lhsFirst at hfl
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  delta armOpIns at hc; dsimp only at hc
  have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_left _ hr)
  have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_right _ hr)
  have hdst' : ∀ r ∈ tupDstGprs (ts := [.bool]) (pd, ()), r ∉ armScratch := by
    delta tupDstGprs; simpa using hdst
  refine armFallsTo_of_wp (armWp_mono (armCmpOp_wp co pa pb pd hc hga hgb hdst' hpa hpb) ?_)
  rintro s' ⟨hpd, hfc, hdm, hfr⟩
  rw [show tupDstGprs (ts := [.bool]) (pd, ()) = pd.gprs by
    delta tupDstGprs; exact List.append_nil _] at hfr
  exact ⟨⟨hpd, hfc hfl, hdm⟩, hfr⟩

/-- Bit-test flag reuse specification matching `GprTarget.testOp_boolFlag_spec` for `armGpr`. -/
theorem armTestOp_boolFlag_spec (_ : armGpr.hasTestFlags = true)
    {h : Host} {k n : Nat} {neg : Bool}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {pd : PDst Reg Empty ArmCond .bool}
    {c : List Directive} {clob : FlagMask} {va vb : BitVec n} {cnd : ArmCond}
    {s : MachineData} {post : MachineState → Prop}
    (hcl : clob ≠ FlagMask.none)
    (hcc : armGpr.condOfCmp? (if neg then .ne else .eq) = some cnd)
    (hc0 : armGpr.testOp n neg pa pb pd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ armScratch)
    (hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    armMach.FallsTo armGpr.condReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n
        armMach.PDstHolds s' .bool pd res ∧ armMach.evalCond s' cnd = res ∧
        armMach.mem s' = armMach.mem s) post := by
  have hcond : cnd = if neg then .ne else .eq := by
    cases neg <;> exact (Option.some.inj hcc).symm
  subst hcond
  refine armFallsTo_of_wp (armWp_mono (armTestOp_wp neg pa pb pd hc0 hargs hd hpa hpb) ?_)
  rintro s' ⟨⟨hpd, _, hst⟩, hdm, hfr⟩
  exact ⟨⟨hpd, hst hcl, hdm⟩, hfr⟩

/-- Vacuous memory-test flag reuse specification (`armGpr.testMem = none`). -/
theorem armTestMem_boolFlag_spec (_ : armGpr.hasTestFlags = true)
    {h : Host} {k w : Nat} {neg : Bool} {a : AddrArg Reg} {pb : PArg Reg Empty ArmCond (.bits w)}
    {pd : PDst Reg Empty ArmCond .bool} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec w} {cnd : ArmCond} {s : MachineData} {post : MachineState → Prop}
    (_hcl : clob ≠ FlagMask.none)
    (_hcc : armGpr.condOfCmp? (if neg then .ne else .eq) = some cnd)
    (hc : armGpr.testMem w neg a pb pd = some (c, clob)) :
    (∀ r ∈ a.regs ++ pb.gprs, r ∉ armScratch) → (∀ r ∈ pd.gprs, r ∉ armScratch) →
    loadVal (armMach.mem s) (.bits w) (a.eval (armMach.getGpr s)) = some va →
    armMach.PArgHolds s (.bits w) pb vb →
    armMach.FallsTo armGpr.condReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w
        armMach.PDstHolds s' .bool pd res ∧ armMach.evalCond s' cnd = res ∧
        armMach.mem s' = armMach.mem s) post := by
  cases hc

/-! ## 2. Flag-Setting ALU (`ADDS`/`SUBS`/`ANDS`) & `armAluZeroOut?` (`op_aluZero_spec`) -/

private theorem flagCmpOk_eqNe_of_status_z {s' : MachineData} {n : Nat} {rv : BitVec n}
    (hz : s'.status.z = (rv == 0#n)) : FlagCmpOk armMach armGpr s' rv 0#n true := by
  intro co cnd hco hcc
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hco
  rcases hco with rfl | rfl <;> (dsimp only at hcc; cases hcc)
  · dsimp only [Machine.evalCond, armMach, armCmpCond, ArmCond.interp, ArmCond.toKraken,
      CondCode.interp, CmpOp.evalBits]
    rw [hz]; by_cases h : rv = 0#n
    · subst h; rw [beq_self_eq_true, decide_eq_true rfl]
    · rw [beq_false_of_ne h, decide_eq_false h]
  · dsimp only [Machine.evalCond, armMach, armCmpCond, ArmCond.interp, ArmCond.toKraken,
      CondCode.interp, CmpOp.evalBits]
    rw [hz]; by_cases h : rv = 0#n
    · subst h; rw [beq_self_eq_true, Bool.not_true, decide_eq_false (fun hn => hn rfl)]
    · rw [beq_false_of_ne h, Bool.not_false, decide_eq_true h]

private theorem armBinDirFlags_wp [Host] (k : ArmBinK) (hk : k = .add ∨ k = .sub ∨ k = .and)
    (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    let res := armBinEval k
      ((s.regs.getXReg ra).toBitVec.setWidth w.bits)
      ((s.regs.getXReg rb).toBitVec.setWidth w.bits)
    _root_.Program.wp [Kraken.Directive.instr (armBinDirFlagsI k w d ra rb)] (fun s' =>
      s'.regs = (wr s d (res.setWidth 64)).regs ∧
      s'.dmem = s.dmem ∧
      s'.status.z = (res == 0#w.bits)) (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hkQ => by
    rcases hk with rfl | rfl | rfl <;> cases w <;>
      (dsimp only [armBinDirFlagsI, armIselInsI]
       simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero,
         BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq,
         StatusFlags.adds, StatusFlags.subs, StatusFlags.from_result, BitVec.zero];
       exact hkQ _ ⟨rfl, rfl, rfl⟩)

private theorem armAddSubImmFlags_step_wp [Host] {n : Nat} (hn : n = 32 ∨ n = 64)
    (isSub : Bool) (d rx : XReg) (c : BitVec n) {ei : ExtOrImmReg}
    (hei : armImm12? c = some ei) (s : MachineData) :
    let vx := (s.regs.getXReg rx).toBitVec.setWidth n
    let res := if isSub then vx - c else vx + c
    _root_.Program.wp [Kraken.Directive.instr (armIselInsI (if isSub then
      .SUBS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei
      else .ADDS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei))] (fun s' =>
      s'.regs = (wr s d (res.setWidth 64)).regs ∧
      s'.dmem = s.dmem ∧
      s'.status.z = (res == 0#n)) (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hkQ => by
    have hn64 : n ≤ 64 := by rcases hn with rfl | rfl <;> decide
    have himm := armImm12_some hn64 hei (armWidthOf n) p s.regs
    dsimp only [ExtOrImmReg.interp] at himm
    rcases hn with rfl | rfl <;> cases isSub <;>
      (simp only [↓reduceIte, Bool.false_eq_true, t_step_simp, armWidthOf] at himm ⊢;
       rw [himm];
       simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq,
         StatusFlags.adds, StatusFlags.subs, StatusFlags.from_result, BitVec.zero];
       exact hkQ _ ⟨rfl, rfl, rfl⟩)

private theorem armAddSubImmFlagsI_wp [Host] {n : Nat} (hn : n = 32 ∨ n = 64) (isSub : Bool)
    (d rx : XReg) (c : BitVec n) {dir : Instr}
    (h : armAddSubImmFlagsI? isSub (armWidthOf n) d rx c = some dir) (s : MachineData) :
    let vx := (s.regs.getXReg rx).toBitVec.setWidth n
    let res := if isSub then vx - c else vx + c
    _root_.Program.wp [Kraken.Directive.instr dir] (fun s' =>
      s'.regs = (wr s d (res.setWidth 64)).regs ∧
      s'.dmem = s.dmem ∧
      s'.status.z = (res == 0#n)) (fun _ _ => False) s := by
  dsimp only [armAddSubImmFlagsI?] at h
  cases h1 : armImm12? c with
  | some ei =>
    rw [h1] at h; cases Option.some.inj h
    exact armAddSubImmFlags_step_wp hn isSub d rx c h1 s
  | none =>
    rw [h1] at h
    cases h2 : armImm12? (-c) with
    | none => rw [h2] at h; cases h
    | some ei =>
      rw [h2] at h; cases Option.some.inj h
      have hswap := armAddSubImmFlags_step_wp hn (!isSub) d rx (-c) h2 s
      have hopEq :
          (if !isSub then Operation.SUBS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei
           else Operation.ADDS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei) =
          (if isSub then Operation.ADDS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei
           else Operation.SUBS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei) := by
        cases isSub <;> rfl
      rw [hopEq] at hswap
      refine armWp_mono hswap fun s' ⟨hr, hdm, hz⟩ => ?_
      cases isSub <;>
        simpa [Bool.false_eq_true, Bool.not_false, Bool.not_true,
          BitVec.sub_eq_add_neg, BitVec.sub_neg] using And.intro hr (And.intro hdm hz)

private theorem armLogicImmFlagsDir_wp [Host] {n : Nat} (hn : n = 32 ∨ n = 64)
    (d rx : XReg) (c64 : BitVec 64) {dir : Instr}
    (hdir : armLogicImmFlagsDirI .and (armWidthOf n) d rx (Int64.ofBitVec c64) = some dir)
    (s : MachineData) :
    let res := ((s.regs.getXReg rx).toBitVec.setWidth n) &&& (c64.setWidth n)
    _root_.Program.wp [Kraken.Directive.instr dir] (fun s' =>
      s'.regs = (wr s d (res.setWidth 64)).regs ∧
      s'.dmem = s.dmem ∧
      s'.status.z = (res == 0#n)) (fun _ _ => False) s := by
  dsimp only [armLogicImmFlagsDirI] at hdir
  cases Option.some.inj hdir
  refine armDirFallsTo_wp fun {_} p next jmp Q hkQ => by
    rcases hn with rfl | rfl <;>
      (dsimp only [armIselInsI, armWidthOf]
       simp only [Nat.reduceBEq, t_step_simp, RegWidth.bits,
         MemWidth.bits, int64_toInt_ofBitVec_setWidth, StatusFlags.from_result, BitVec.zero]
       exact hkQ _ ⟨rfl, rfl, rfl⟩)

private theorem armAndZeroFlags_wp [Host] {n : Nat} (hn : n = 32 ∨ n = 64)
    (d : XReg) (s : MachineData) :
    _root_.Program.wp [Kraken.Directive.instr (armIselInsI
        (.ANDS_s (zr d (armWidthOf n)) (xzr (armWidthOf n))
          { reg := xzr (armWidthOf n), amount := 0, shift := .LSL }))]
      (fun s' => s'.regs = (wr s d ((0#n).setWidth 64)).regs ∧
        s'.dmem = s.dmem ∧ s'.status.z = (0#n == 0#n)) (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hkQ => by
    rcases hn with rfl | rfl <;>
      (dsimp only [armIselInsI, armWidthOf]
       simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
         RegWidth.bits, MemWidth.bits, StatusFlags.from_result, BitVec.zero, BitVec.and_zero]
       exact hkQ _ ⟨rfl, rfl, rfl⟩)

private theorem armAndSelfFlags_wp [Host] {n : Nat} (hn : n = 32 ∨ n = 64)
    (d rx : XReg) (s : MachineData) :
    let v := (s.regs.getXReg rx).toBitVec.setWidth n
    _root_.Program.wp [Kraken.Directive.instr (armIselInsI
        (.ANDS_s (zr d (armWidthOf n)) (zr rx (armWidthOf n)) (sh rx)))]
      (fun s' => s'.regs = (wr s d (v.setWidth 64)).regs ∧
        s'.dmem = s.dmem ∧ s'.status.z = (v == 0#n)) (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hkQ => by
    rcases hn with rfl | rfl <;>
      (dsimp only [armIselInsI, armWidthOf]
       simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
         RegWidth.bits, MemWidth.bits, StatusFlags.from_result, BitVec.zero, BitVec.and_self]
       exact hkQ _ ⟨rfl, rfl, rfl⟩)

private theorem armNegFlags_wp [Host] {n : Nat} (hn : n = 32 ∨ n = 64)
    (d rx : XReg) (s : MachineData) :
    let v := (s.regs.getXReg rx).toBitVec.setWidth n
    _root_.Program.wp [Kraken.Directive.instr (armIselInsI
        (.SUBS_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx)))]
      (fun s' => s'.regs = (wr s d ((0#n - v).setWidth 64)).regs ∧
        s'.dmem = s.dmem ∧ s'.status.z = (0#n - v == 0#n)) (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hkQ => by
    rcases hn with rfl | rfl <;>
      (dsimp only [armIselInsI, armWidthOf]
       simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
         RegWidth.bits, MemWidth.bits, StatusFlags.subs, StatusFlags.from_result, BitVec.zero]
       exact hkQ _ ⟨rfl, rfl, rfl⟩)

private theorem bv_not_eq_allOnes_sub {n : Nat} (x : BitVec n) : ~~~x = ~~~0#n - x := by
  have h1 : x + ~~~x = ~~~0#n := by
    apply BitVec.eq_of_toNat_eq
    have hlt := x.isLt
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_not, BitVec.toNat_zero, Nat.sub_zero,
      Nat.add_comm, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hlt)]
    exact Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.zero_lt_one)
  rw [← h1, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv_and_allOnes {n : Nat} (x : BitVec n) : x &&& ~~~0#n = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, decide_eq_true hi,
    Bool.not_false, Bool.and_true]

private theorem armWrFlagsScr_after_scratch_core [Host] {c : List Directive} {n : Nat}
    (hn64 : n ≤ 64) (d : XReg) {scrA : List (Reg × BitVec 64)}
    {s s₂ : MachineData} {target : BitVec n}
    (hwp : _root_.Program.wp c (fun s' =>
      s'.regs = (wr s₂ d (target.setWidth 64)).regs ∧
      s'.dmem = s₂.dmem ∧
      s'.status.z = (target == 0#n)) (fun _ _ => False) s₂)
    (hd₂ : s₂.dmem = s.dmem)
    (hfr₂ : armMach.Frame armCondReads s s₂ armScratch [] maskNone)
    (hscr₂ : ScrOk armMach armScratch scrA s₂) :
    _root_.Program.wp c (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n target ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNZCV ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrA s' ∧
        s'.regs.getXReg .X16 = s₂.regs.getXReg .X16) ∧
      (maskNZCV ≠ FlagMask.none → FlagCmpOk armMach armGpr s' target 0#n true))
      (fun _ _ => False) s₂ :=
  armWp_mono hwp fun s' ⟨hregs, hdmem, hz⟩ => by
    have hget : ∀ r, get s' r = get (wr s₂ d (target.setWidth 64)) r := by
      intro r; cases r <;> simp [get, Reg64s.getRegOrSp64, hregs]
    have hgetX : ∀ x : XReg, s'.regs.getXReg x = (wr s₂ d (target.setWidth 64)).regs.getXReg x :=
      fun x => by rw [hregs]
    refine ⟨⟨⟨hn64, ?_⟩, fun hn32 => ?_⟩, hdmem.trans hd₂,
      armFrame_nzcv fun r hr => by
        have h2 := hfr₂.1 r fun hm => hr (List.mem_cons_of_mem _ hm)
        dsimp only [armMach] at h2 ⊢
        rw [hget r, get_wr_of_ne s₂ d _ r fun e => hr (by subst e; exact List.mem_cons_self)]
        exact h2,
      fun hd => ⟨fun p hmem => by
        have h2 := hscr₂ p hmem
        have hnr : p.1 ≠ .reg d := fun e => hd (e ▸ h2.1)
        refine ⟨h2.1, ?_⟩
        dsimp only [armMach] at h2 ⊢
        rw [hget p.1, get_wr_of_ne s₂ d _ p.1 hnr]; exact h2.2,
        by
          rw [hgetX .X16]
          exact Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hd).1⟩,
      fun _ => flagCmpOk_eqNe_of_status_z hz⟩
    · dsimp only [armMach]
      rw [hget, get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]
    · subst hn32; dsimp only [armMach]; rw [hget, get_wr_same]

private theorem armBinOpFlagsScr_fb_wp [Host] {scr : List (Reg × BitVec 64)} (k : ArmBinK)
    (hk : k = .add ∨ k = .sub ∨ k = .and) {n : Nat} (hn : n = 32 ∨ n = 64)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) {va vb : BitVec n}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (h : (armArgInScr scr .X16 pa >>= fun a => armArgInScr a.2.2 .X17 pb >>= fun b =>
      some (a.1 ++ b.1 ++ [armBinDirFlagsI k (armWidthOf n) d a.2.1 b.2.1],
        maskNZCV, b.2.2)) = some (c, clob, scrOut))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
      (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
      (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn with rfl | rfl <;> decide
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨ca, ra, scr₁⟩, ha, ⟨cb, rb, scr₂⟩, hb, rfl, rfl, rfl⟩
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine armWp_append (armArgs2Scr_wp hn64 hn64 ha hb hpa hpb hga hgb hscr) ?_
  rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂, hscr₂, hx16_2⟩
  refine armWp_mono (armWrFlagsScr_after_scratch_core hn64 d
      (target := armBinEval k va vb) ?_ hd₂ hfr₂ hscr₂)
    fun s' ⟨hg, hm, hfr, hsc16, hfc⟩ =>
      ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun h => by
        rcases h with hpaReg | ⟨hmul, _⟩
        · exact (hsc16 hd).2.trans (hx16_2 hpaReg)
        · rcases hk with h | h | h <;> cases (h.symm.trans hmul)⟩, hfc⟩
  have hwp := armBinDirFlags_wp k hk (armWidthOf n) d ra rb s₂
  rcases hn with rfl | rfl
  · rw [show armWidthOf 32 = .W32 from rfl] at hwp
    simp only [RegWidth.bits, MemWidth.bits] at hra hrb hwp ⊢
    rw [hra, hrb] at hwp; exact hwp
  · rw [show armWidthOf 64 = .W64 from rfl] at hwp
    simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hra hrb hwp ⊢
    rw [hra, hrb] at hwp; exact hwp

private theorem armBinOpFlagsScr_single_wp [Host] {scr : List (Reg × BitVec 64)} (k : ArmBinK)
    {n : Nat} (hn64 : n ≤ 64) {pa pb : PArg Reg Empty ArmCond (.bits n)} (d : XReg)
    {va vb : BitVec n} {dir : Instr} {s : MachineData}
    (hwp : _root_.Program.wp [Kraken.Directive.instr dir] (fun s' =>
      s'.regs = (wr s d ((armBinEval k va vb).setWidth 64)).regs ∧
      s'.dmem = s.dmem ∧ s'.status.z = (armBinEval k va vb == 0#n)) (fun _ _ => False) s)
    (hscr : ScrOk armMach armScratch scr s) :
    _root_.Program.wp (emitClean [dir]) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNZCV ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scr s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
      (maskNZCV ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
      (fun _ _ => False) s := by
  rw [emitClean_cons, emitClean_nil]
  exact armWp_mono (armWrFlagsScr_after_scratch_core hn64 d hwp rfl
      (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) hscr)
    fun _ ⟨hg, hm, hfr, hsc16, hfc⟩ =>
      ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩, hfc⟩

private theorem armBinOpFlagsScr_andImm_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n = 32 ∨ n = 64) {pa pb : PArg Reg Empty ArmCond (.bits n)} (d rx : XReg)
    (imm : BitVec n) {vr va vb : BitVec n} {c : List Instr} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth n = vr) (heval : va &&& vb = vr &&& imm)
    (hscr : ScrOk armMach armScratch scr s)
    {fb : Option (List Instr × FlagMask × List (Reg × BitVec 64))}
    (hc : (if imm == 0#n then
        some ([armIselInsI (.ANDS_s (zr d (armWidthOf n)) (xzr (armWidthOf n))
          { reg := xzr (armWidthOf n), amount := 0, shift := .LSL })], maskNZCV, scr)
      else if imm == ~~~0#n then
        some ([armIselInsI (.ANDS_s (zr d (armWidthOf n)) (zr rx (armWidthOf n)) (sh rx))],
          maskNZCV, scr)
      else if armIsValidLogicalImm (armWidthOf n) (imm.setWidth 64) then
        do let dir ←
             armLogicImmFlagsDirI .and (armWidthOf n) d rx (Int64.ofBitVec (imm.setWidth 64))
           some ([dir], maskNZCV, scr)
      else fb) = some (c, clob, scrOut))
    (hfb : fb = some (c, clob, scrOut) →
      _root_.Program.wp (emitClean c) (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval .and va vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
        (XRegOrSp.reg d ∉ armScratch → ScrOk armMach armScratch scrOut s' ∧
          (((∃ rx', pa = .gpr (.reg rx')) ∨ (ArmBinK.and = .mul ∧ ∃ rx', pb = .gpr (.reg rx'))) →
            s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
        (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval .and va vb) 0#n true))
        (fun _ _ => False) s) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval .and va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch → ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx', pa = .gpr (.reg rx')) ∨ (ArmBinK.and = .mul ∧ ∃ rx', pb = .gpr (.reg rx'))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
      (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval .and va vb) 0#n true))
      (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn with rfl | rfl <;> decide
  by_cases h0 : (imm == 0#n) = true
  · rw [ite_eq_left h0] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
    have hev : armBinEval .and va vb = 0#n := by
      dsimp only [armBinEval]; rw [heval, beq_iff_eq.mp h0, BitVec.and_zero]
    exact armBinOpFlagsScr_single_wp (pa := pa) (pb := pb) .and hn64 d
      (hev ▸ armAndZeroFlags_wp hn d s) hscr
  · rw [ite_eq_right h0] at hc
    by_cases hm1 : (imm == ~~~0#n) = true
    · rw [ite_eq_left hm1] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
      have hev : armBinEval .and va vb = (s.regs.getXReg rx).toBitVec.setWidth n := by
        dsimp only [armBinEval]; rw [heval, beq_iff_eq.mp hm1, bv_and_allOnes, hrx]
      exact armBinOpFlagsScr_single_wp (pa := pa) (pb := pb) .and hn64 d
        (hev ▸ armAndSelfFlags_wp hn d rx s) hscr
    · rw [ite_eq_right hm1] at hc
      by_cases hval : armIsValidLogicalImm (armWidthOf n) (imm.setWidth 64) = true
      · rw [ite_eq_left hval] at hc
        rcases Option.bind_eq_some_iff.mp hc with ⟨dir, hdir, hc'⟩
        rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
        have hev : armBinEval .and va vb =
            ((s.regs.getXReg rx).toBitVec.setWidth n) &&& ((imm.setWidth 64).setWidth n) := by
          dsimp only [armBinEval]
          rw [heval, hrx, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]
        exact armBinOpFlagsScr_single_wp (pa := pa) (pb := pb) .and hn64 d
          (hev ▸ armLogicImmFlagsDir_wp hn d rx (imm.setWidth 64) hdir s) hscr
      · rw [ite_eq_right hval] at hc; exact hfb hc

private theorem armBinOpFlagsScr_regImm_wp [Host] {scr : List (Reg × BitVec 64)} (k : ArmBinK)
    (hk' : k = .add ∨ k = .sub ∨ k = .and) {n : Nat} (hn3264 : n = 32 ∨ n = 64)
    (ra : XReg) (imm : BitVec n) (d : XReg) {va vb : BitVec n}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (hc : armBinOpFlagsScrCore scr k n (.gpr (.reg ra)) (.imm imm) d = some (c, clob, scrOut))
    (hga : ∀ r ∈ (PArg.gpr (.reg ra) : PArg Reg Empty ArmCond (.bits n)).gprs, r ∉ armScratch)
    (hgb : ∀ r ∈ (PArg.imm imm : PArg Reg Empty ArmCond (.bits n)).gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) (.gpr (.reg ra)) va)
    (hpb : armMach.PArgHolds s (.bits n) (.imm imm) vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch → ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, (PArg.gpr (.reg ra) : PArg Reg Empty ArmCond (.bits n)) = .gpr (.reg rx)) ∨
          (k = .mul ∧ ∃ rx, (PArg.imm imm : PArg Reg Empty ArmCond (.bits n)) = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
      (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
      (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn3264 with rfl | rfl <;> decide
  have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
    simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
  have him : imm = vb := hpb
  dsimp only [armBinOpFlagsScrCore] at hc
  rcases hk' with rfl | rfl | rfl <;> dsimp only at hc
  · cases hadd : armAddSubImmFlagsI? false (armWidthOf n) d ra imm with
    | some dir =>
      rw [hadd] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
      have hev : armBinEval .add va vb = (s.regs.getXReg ra).toBitVec.setWidth n + imm := by
        dsimp only [armBinEval]; rw [hra, him]
      exact armBinOpFlagsScr_single_wp (pa := .gpr (.reg ra)) (pb := .imm imm) .add hn64 d
        (hev ▸ armAddSubImmFlagsI_wp hn3264 false d ra imm hadd s) hscr
    | none =>
      rw [hadd] at hc
      exact armBinOpFlagsScr_fb_wp .add (.inl rfl) hn3264 (.gpr (.reg ra)) (.imm imm) d
        (by dsimp only [armArgInScr, bind, Option.bind]; exact hc) hga hgb hscr hpa hpb
  · cases hsub : armAddSubImmFlagsI? true (armWidthOf n) d ra imm with
    | some dir =>
      rw [hsub] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
      have hev : armBinEval .sub va vb = (s.regs.getXReg ra).toBitVec.setWidth n - imm := by
        dsimp only [armBinEval]; rw [hra, him]
      exact armBinOpFlagsScr_single_wp (pa := .gpr (.reg ra)) (pb := .imm imm) .sub hn64 d
        (hev ▸ armAddSubImmFlagsI_wp hn3264 true d ra imm hsub s) hscr
    | none =>
      rw [hsub] at hc
      exact armBinOpFlagsScr_fb_wp .sub (.inr (.inl rfl)) hn3264 (.gpr (.reg ra)) (.imm imm) d
        (by dsimp only [armArgInScr, bind, Option.bind]; exact hc) hga hgb hscr hpa hpb
  · exact armBinOpFlagsScr_andImm_wp hn3264 (pa := .gpr (.reg ra)) (pb := .imm imm)
      d ra imm hra (by rw [him]) hscr hc fun hc' =>
        armBinOpFlagsScr_fb_wp .and (.inr (.inr rfl)) hn3264 (.gpr (.reg ra)) (.imm imm) d
          (by dsimp only [armArgInScr, bind, Option.bind]; exact hc') hga hgb hscr hpa hpb

private theorem armBinOpFlagsScr_immReg_wp [Host] {scr : List (Reg × BitVec 64)} (k : ArmBinK)
    (hk' : k = .add ∨ k = .sub ∨ k = .and) {n : Nat} (hn3264 : n = 32 ∨ n = 64)
    (imm : BitVec n) (rb : XReg) (d : XReg) {va vb : BitVec n}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (hc : armBinOpFlagsScrCore scr k n (.imm imm) (.gpr (.reg rb)) d = some (c, clob, scrOut))
    (hga : ∀ r ∈ (PArg.imm imm : PArg Reg Empty ArmCond (.bits n)).gprs, r ∉ armScratch)
    (hgb : ∀ r ∈ (PArg.gpr (.reg rb) : PArg Reg Empty ArmCond (.bits n)).gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) (.imm imm) va)
    (hpb : armMach.PArgHolds s (.bits n) (.gpr (.reg rb)) vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch → ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, (PArg.imm imm : PArg Reg Empty ArmCond (.bits n)) = .gpr (.reg rx)) ∨
          (k = .mul ∧ ∃ rx, (PArg.gpr (.reg rb) : PArg Reg Empty ArmCond (.bits n)) =
            .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
      (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
      (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn3264 with rfl | rfl <;> decide
  have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
    simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
  have him : imm = va := hpa
  have liftFb : ∀ {k' : ArmBinK},
      (armArgInScr scr .X16 (.imm imm) >>= fun a =>
        some (a.1 ++ [armBinDirFlagsI k' (armWidthOf n) d a.2.1 rb], maskNZCV, a.2.2)) =
        some (c, clob, scrOut) →
      (armArgInScr scr .X16 (.imm imm) >>= fun a =>
        armArgInScr a.2.2 .X17 (.gpr (.reg rb) : PArg Reg Empty ArmCond (.bits n)) >>=
        fun b => some (a.1 ++ b.1 ++ [armBinDirFlagsI k' (armWidthOf n) d a.2.1 b.2.1],
          maskNZCV, b.2.2)) = some (c, clob, scrOut) := fun ha => by
    rcases Option.bind_eq_some_iff.mp ha with ⟨⟨ca', ra, scr'⟩, h1, h2⟩
    rcases Option.some.inj h2 with ⟨rfl, rfl, rfl⟩
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
    exact ⟨(ca', ra, scr'), h1, ([], rb, scr'), rfl, by simp⟩
  dsimp only [armBinOpFlagsScrCore] at hc
  rcases hk' with rfl | rfl | rfl <;> dsimp only at hc
  · cases hadd : armAddSubImmFlagsI? false (armWidthOf n) d rb imm with
    | some dir =>
      rw [hadd] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
      have hev : armBinEval .add va vb = (s.regs.getXReg rb).toBitVec.setWidth n + imm := by
        dsimp only [armBinEval]; rw [hrb, him, BitVec.add_comm]
      exact armBinOpFlagsScr_single_wp (pa := .imm imm) (pb := .gpr (.reg rb)) .add hn64 d
        (hev ▸ armAddSubImmFlagsI_wp hn3264 false d rb imm hadd s) hscr
    | none =>
      rw [hadd] at hc
      exact armBinOpFlagsScr_fb_wp .add (.inl rfl) hn3264 (.imm imm) (.gpr (.reg rb)) d
        (liftFb hc) hga hgb hscr hpa hpb
  · by_cases h0 : (imm == 0#n) = true
    · rw [ite_eq_left h0] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
      have him0 : va = 0#n := him ▸ beq_iff_eq.mp h0
      have hev : armBinEval .sub va vb = 0#n - (s.regs.getXReg rb).toBitVec.setWidth n := by
        dsimp only [armBinEval]; rw [him0, hrb]
      exact armBinOpFlagsScr_single_wp (pa := .imm imm) (pb := .gpr (.reg rb)) .sub hn64 d
        (hev ▸ armNegFlags_wp hn3264 d rb s) hscr
    · rw [ite_eq_right h0] at hc
      by_cases hm1 : (imm == ~~~0#n) = true
      · rw [ite_eq_left hm1] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
        have hnot : ~~~vb = va - vb := (him ▸ beq_iff_eq.mp hm1) ▸ bv_not_eq_allOnes_sub vb
        have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
        rw [emitClean_cons, emitClean_nil]
        refine armWp_mono (armWrDstScr_wp_core hn64
            (armOrnNotDir_wp (armWidthOf n) d rb s) rfl hfr0 hscr ?_ ?_)
          fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, fun hd =>
            ⟨(hx.2.2.2 hd).1, fun _ => (hx.2.2.2 hd).2⟩, fun hne => absurd rfl hne⟩
        · rcases hn3264 with rfl | rfl
          · simp [armWidthOf, RegWidth.bits, MemWidth.bits, hrb, armBinEval, hnot]
          · rw [BitVec.setWidth_eq] at hrb
            simp [armWidthOf, RegWidth.bits, MemWidth.bits, hrb, armBinEval, hnot]
        · intro hn32; subst hn32
          simp [armWidthOf, RegWidth.bits, MemWidth.bits, hrb, armBinEval, hnot]
      · rw [ite_eq_right hm1] at hc
        exact armBinOpFlagsScr_fb_wp .sub (.inr (.inl rfl)) hn3264 (.imm imm) (.gpr (.reg rb)) d
          (liftFb hc) hga hgb hscr hpa hpb
  · exact armBinOpFlagsScr_andImm_wp hn3264 (pa := .imm imm) (pb := .gpr (.reg rb))
      d rb imm hrb (by rw [him, BitVec.and_comm]) hscr hc fun hc' =>
        armBinOpFlagsScr_fb_wp .and (.inr (.inr rfl)) hn3264 (.imm imm) (.gpr (.reg rb)) d
          (liftFb hc') hga hgb hscr hpa hpb

private theorem armBinOpFlagsScr_core_wp [Host] {scr : List (Reg × BitVec 64)} (k : ArmBinK)
    (hk' : k = .add ∨ k = .sub ∨ k = .and) {n : Nat} (hn3264 : n = 32 ∨ n = 64)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hc : armBinOpFlagsScrCore scr k n pa pb d = some (c, clob, scrOut))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch → ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
      (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
      (fun _ _ => False) s := by
  have hfb : (armArgInScr scr .X16 pa >>= fun a => armArgInScr a.2.2 .X17 pb >>= fun b =>
      some (a.1 ++ b.1 ++ [armBinDirFlagsI k (armWidthOf n) d a.2.1 b.2.1],
        maskNZCV, b.2.2)) = some (c, clob, scrOut) → _ := fun h =>
    armBinOpFlagsScr_fb_wp k hk' hn3264 pa pb d h hga hgb hscr hpa hpb
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with
    | SP => cases pb with
      | vec v => exact v.elim
      | gpr _ | imm _ =>
        dsimp only [armBinOpFlagsScrCore] at hc; rcases hk' with rfl | rfl | rfl <;> exact hfb hc
    | reg ra => cases pb with
      | vec v => exact v.elim
      | gpr r2 => cases r2 with
        | SP | reg _ =>
          dsimp only [armBinOpFlagsScrCore] at hc; rcases hk' with rfl | rfl | rfl <;> exact hfb hc
      | imm imm => exact armBinOpFlagsScr_regImm_wp k hk' hn3264 ra imm d hc hga hgb hscr hpa hpb
  | imm imm => cases pb with
    | vec v => exact v.elim
    | imm _ =>
      dsimp only [armBinOpFlagsScrCore] at hc; rcases hk' with rfl | rfl | rfl <;> exact hfb hc
    | gpr r => cases r with
      | SP =>
        dsimp only [armBinOpFlagsScrCore] at hc; rcases hk' with rfl | rfl | rfl <;> exact hfb hc
      | reg rb => exact armBinOpFlagsScr_immReg_wp k hk' hn3264 imm rb d hc hga hgb hscr hpa hpb

/-- Scratch-aware weakest-precondition specification for `armBinOpFlagsScrIns`, proving `GprHoldsZ`,
`Frame`, `ScrOk`, `.X16` preservation, and `FlagCmpOk ... true` when `clob ≠ FlagMask.none`. -/
private theorem armBinOpFlagsScr_wp_core [Host] {scr : List (Reg × BitVec 64)} (k : ArmBinK)
    {n : Nat} (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) (vh : VariantHint)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hc : armBinOpFlagsScrIns scr k n pa pb d vh = some (c, clob, scrOut))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch → ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
      (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
      (fun _ _ => False) s := by
  have runNonFlag : armBinOpScrIns scr k n pa pb d = some (c, clob, scrOut) →
      _root_.Program.wp (emitClean c) (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
        (XRegOrSp.reg d ∉ armScratch → ScrOk armMach armScratch scrOut s' ∧
          (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
            s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
        (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
        (fun _ _ => False) s := fun hc' => by
    have hcl : clob = maskNone := armBinOpScrIns_clob_none scr k pa pb d hc'
    exact armWp_mono (armBinOpScr_wp_core k pa pb d hc' hga hgb hscr hpa hpb)
      fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, fun hne => absurd hcl hne⟩
  cases k with
  | or | xor | mul => dsimp only [armBinOpFlagsScrIns] at hc; exact runNonFlag hc
  | add | sub | «and» =>
    dsimp only [armBinOpFlagsScrIns] at hc
    cases hfl : (!(n == 32 || n == 64) || armUsePlainBin vh pa pb)
    · simp only [Bool.not_true, Bool.false_or, hfl, Bool.false_eq_true, ↓reduceIte] at hc
      have hn3264 : n = 32 ∨ n = 64 := by
        have h1 : (n == 32 || n == 64) = true := by cases h : (n == 32 || n == 64) <;> simp_all
        simpa [Bool.or_eq_true, beq_iff_eq] using h1
      exact armBinOpFlagsScr_core_wp _
        (by first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl))
        hn3264 pa pb d hc hga hgb hscr hpa hpb
    · simp only [Bool.not_true, Bool.false_or, hfl, ↓reduceIte] at hc; exact runNonFlag hc

/-- Weakest-precondition specification for `armBinOpFlagsIns`, proving `GprHoldsZ`, `Frame`,
and `FlagCmpOk ... true` whenever `clob ≠ FlagMask.none`. -/
theorem armBinOpFlags_wp [Host] (k : ArmBinK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) (vh : VariantHint)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armBinOpFlagsIns k n pa pb d vh = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
      (fun _ _ => False) s := by
  unfold armBinOpFlagsIns at hc
  obtain ⟨⟨c', clob', scrOut⟩, hc', hpair⟩ := Option.map_eq_some_iff.mp hc; cases hpair
  exact armWp_mono (armBinOpFlagsScr_wp_core k pa pb d vh hc' hga hgb (scrOk_nil s) hpa hpb)
    fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.2⟩

private theorem armAluZeroOut_elim {sig : List Ty} {w : Nat} {code : OpCode sig [.bits w]}
    {pd : PDst Reg Empty ArmCond (.bits w)} {eqNe : Bool}
    (hfl : armAluZeroOut? w code pd = some eqNe)
    {Q : ∀ {sig}, OpCode sig [.bits w] → PDst Reg Empty ArmCond (.bits w) → Bool → Prop}
    (hadd : ∀ d, Q (.add (.bits w)) (.gpr (.reg d)) true)
    (hsub : ∀ d, Q (.sub (.bits w)) (.gpr (.reg d)) true)
    (hand : ∀ d, Q (.and (.bits w)) (.gpr (.reg d)) true) :
    Q code pd eqNe := by
  delta armAluZeroOut? at hfl
  by_cases hw : (!(w == 32 || w == 64)) = true
  · rw [ite_eq_left hw] at hfl; cases hfl
  rw [ite_eq_right hw] at hfl
  cases pd with
  | vec v => exact v.elim
  | gpr r => cases r with
    | SP => cases hfl
    | reg d =>
      cases code with
      | add _ => cases Option.some.inj hfl; exact hadd d
      | sub _ => cases Option.some.inj hfl; exact hsub d
      | «and» _ => cases Option.some.inj hfl; exact hand d
      | _ => cases hfl

/-- Soundness specification matching `GprTarget.op_aluZero_spec` for `armGpr`. -/
theorem armAluZeroOut_spec {h : Host} {k : Nat} {sig : List Ty} {w : Nat}
    {code : OpCode sig [.bits w]} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {pd : PDst Reg Empty ArmCond (.bits w)} {eqNe : Bool} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {vs : Tup Val sig} {P : Tup Val [.bits w] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hfl : armGpr.aluZeroOut? w code pd = some eqNe) (hcl : clob ≠ FlagMask.none)
    (hc0 : armGpr.op code pas (pd, ()) vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (_hdst : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hvs : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armGpr.condReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ armMach.PDstHolds s' (.bits w) pd rv ∧
          (∀ rd, w = 32 → pd = .gpr rd →
            armGpr.zeroUpper32Op code pas (.gpr rd, ()) = true →
            armMach.getGpr s' rd = rv.setWidth 64) ∧
          FlagCmpOk armMach armGpr s' rv 0#w eqNe) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  have mkBin : ∀ (bk : ArmBinK) {code' : OpCode [.bits w, .bits w] [.bits w]}
      {pas' : Tup (PArg Reg Empty ArmCond) [.bits w, .bits w]} {d : XReg}
      {vs' : Tup Val [.bits w, .bits w]},
      armGpr.op code' pas' (.gpr (.reg d), ()) vh = some (c, clob) →
      (∀ ci, armOpIns code' pas' (.gpr (.reg d), ()) vh = some (ci, clob) →
        armBinOpFlagsIns bk w pas'.1 pas'.2.1 d vh = some (ci, clob)) →
      (∀ r ∈ tupArgGprs pas', r ∉ armScratch) → TRel (armMach.PArgHolds s) pas' vs' →
      P (armBinEval bk vs'.1 vs'.2.1, ()) →
      armMach.FallsTo armGpr.condReads h k c
        ((@PDst.gpr Reg Empty ArmCond (.bits w) (.reg d)).gprs ++ armScratch) [] clob s
        (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧
            armMach.PDstHolds s' (.bits w) (.gpr (.reg d)) rv ∧
            (∀ rd, w = 32 → (@PDst.gpr Reg Empty ArmCond (.bits w) (.reg d)) = .gpr rd →
              armGpr.zeroUpper32Op code' pas' (.gpr rd, ()) = true →
              armMach.getGpr s' rd = rv.setWidth 64) ∧
            FlagCmpOk armMach armGpr s' rv 0#w true) ∧
          armMach.mem s' = armMach.mem s) post :=
      fun bk {_ pas' d vs'} hc0' hbi hargs' hvs' hP => by
    obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0'
    rcases pas' with ⟨pa, pb, ⟨⟩⟩; rcases vs' with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hvs'
    have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
      hargs' r (by rw [tupArgGprs_cons, List.mem_append]; exact Or.inl hr)
    have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
      hargs' r (by rw [tupArgGprs_cons, List.mem_append, tupArgGprs_cons, List.mem_append]
                   exact Or.inr (Or.inl hr))
    exact armFallsTo_of_wp (armWp_mono (armBinOpFlags_wp bk pa pb d vh (hbi ci hc) hga hgb hpa hpb)
      fun s' ⟨hg, hm, hfr, hfc⟩ =>
        ⟨⟨⟨armBinEval bk va vb, hP, hg.1, fun rd hw32 hrd _ => by cases hrd; exact hg.2 hw32,
          hfc hcl⟩, hm⟩, hfr⟩)
  exact armAluZeroOut_elim (Q := fun {sig'} code' pd' eqNe' =>
      ∀ (pas' : Tup (PArg Reg Empty ArmCond) sig') (vs' : Tup Val sig'),
        armGpr.op code' pas' (pd', ()) vh = some (c, clob) →
        (∀ r ∈ tupArgGprs pas', r ∉ armScratch) → TRel (armMach.PArgHolds s) pas' vs' →
        code'.wp vs' P →
        armMach.FallsTo armGpr.condReads h k c (pd'.gprs ++ armScratch) [] clob s
          (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ armMach.PDstHolds s' (.bits w) pd' rv ∧
              (∀ rd, w = 32 → pd' = .gpr rd →
                armGpr.zeroUpper32Op code' pas' (.gpr rd, ()) = true →
                armMach.getGpr s' rd = rv.setWidth 64) ∧
              FlagCmpOk armMach armGpr s' rv 0#w eqNe') ∧
            armMach.mem s' = armMach.mem s) post) hfl
    (fun d pas' vs' hc0' hargs' hvs' hwp' => mkBin .add hc0' (fun _ h => h) hargs' hvs' hwp')
    (fun d pas' vs' hc0' hargs' hvs' hwp' => mkBin .sub hc0' (fun _ h => h) hargs' hvs' hwp')
    (fun d pas' vs' hc0' hargs' hvs' hwp' => mkBin .and hc0' (fun _ h => h) hargs' hvs' hwp')
    pas vs hc0 hargs hvs hwp

private theorem armZeroExtOp_bin_eq_32 {n : Nat} {code : OpCode [.bits n, .bits n] [.bits n]}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    (hneLshr : code ≠ .lshr (.bits n))
    (hnotAnd : ¬(code = .and (.bits n) ∧ (n = 8 ∨ n = 16)))
    (hz : armZeroExtOp code (pa, pb, ()) (.gpr (.reg d), ()) = true) : n = 32 := by
  cases code with
  | «and» _ =>
    by_cases h32 : n = 32
    · exact h32
    · by_cases h8 : n = 8
      · exact absurd ⟨rfl, .inl h8⟩ hnotAnd
      · by_cases h16 : n = 16
        · exact absurd ⟨rfl, .inr h16⟩ hnotAnd
        · exfalso; change ((n == 32) || ((n == 8 || n == 16) && _)) = true at hz
          rw [beq_false_of_ne h32, beq_false_of_ne h8, beq_false_of_ne h16] at hz; cases hz
  | lshr _ => exact absurd rfl hneLshr
  | _ => exact beq_iff_eq.mp hz

private theorem armOpScr_binFlags_spec {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
    (bk : ArmBinK) {code : OpCode [.bits n, .bits n] [.bits n]}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} (d : XReg) (vh : VariantHint)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {va vb : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : (armBinOpFlagsScrIns scr bk n pa pb d vh).map
      (fun x => (emitClean x.1, x.2.1, x.2.2)) = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ armScratch)
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va)
    (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hres : P (armBinEval bk va vb, ()))
    (hbk : (code = .and (.bits n) → bk = .and) ∧ code ≠ .lshr (.bits n)) :
    armMach.FallsTo armCondReads h k c
        (@tupDstGprs Reg Empty ArmCond [.bits n] (.gpr (.reg d), ()) ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s')
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) rvs ∧
          (armZeroExtOp code (pa, pb, ()) (.gpr (.reg d), ()) = true →
            AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (armBinEval bk va vb))) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (bk = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16)) ∧
        (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval bk va vb) 0#n true))
      post := by
  letI := h
  obtain ⟨⟨ci, clob, scrOut⟩, hci, hceq⟩ := Option.map_eq_some_iff.mp hc
  cases hceq
  have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
    hargs r (by rw [tupArgGprs_cons, List.mem_append]; exact Or.inl hr)
  have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
    hargs r (by
      rw [tupArgGprs_cons, List.mem_append, tupArgGprs_cons, List.mem_append]
      exact Or.inr (Or.inl hr))
  by_cases hzAnd : code = .and (.bits n) ∧ (n = 8 ∨ n = 16)
  · rcases hzAnd with ⟨rfl, hn816⟩
    obtain rfl := hbk.1 rfl
    have hci' : armBinOpScrIns scr .and n pa pb d = some (ci, clob, scrOut) := by
      dsimp only [armBinOpFlagsScrIns] at hci
      have hnot3264 : (!(n == 32 || n == 64)) = true := by rcases hn816 with rfl | rfl <;> rfl
      simpa [hnot3264] using hci
    by_cases hz : armZeroExtOp (.and (.bits n)) (pa, pb, ()) (.gpr (.reg d), ()) = true
    · refine armFallsTo_of_wp (armWp_mono
        (armBinOpScr_and816_abi_wp hn816 pa pb d hz hci' hd hscr hpa hpb)
        fun s' ⟨habi, hm, hfr, hs, hx16, hcl⟩ =>
          ⟨⟨⟨(va &&& vb, ()), hres, .cons habi.toGprHolds .nil, fun _ => habi⟩, hm, hs,
            fun hr => congrArg UInt64.toBitVec (hx16 (hr.elim id fun ⟨h, _⟩ => by cases h)),
            fun hne => absurd hcl hne⟩, by simpa [tupDstGprs] using hfr⟩)
    · refine armFallsTo_of_wp
        (armWp_mono (armBinOpFlagsScr_wp_core .and pa pb d vh hci hga hgb hscr hpa hpb)
          fun _ hx => ⟨⟨⟨(va &&& vb, ()), hres, .cons hx.1.1 .nil, fun h => absurd h hz⟩,
            hx.2.1, (hx.2.2.2.1 hd).1, fun hr => congrArg UInt64.toBitVec ((hx.2.2.2.1 hd).2 hr),
            hx.2.2.2.2⟩, by simpa [tupDstGprs] using hx.2.2.1⟩)
  · refine armFallsTo_of_wp
      (armWp_mono (armBinOpFlagsScr_wp_core bk pa pb d vh hci hga hgb hscr hpa hpb)
        fun _ hx => ⟨⟨⟨(armBinEval bk va vb, ()), hres, .cons hx.1.1 .nil, fun hz => by
            have hn32 := armZeroExtOp_bin_eq_32 hbk.2 hzAnd hz; subst hn32
            exact ⟨by decide, hx.1.2 rfl⟩⟩, hx.2.1, (hx.2.2.2.1 hd).1,
          fun hr => congrArg UInt64.toBitVec ((hx.2.2.2.1 hd).2 hr), hx.2.2.2.2⟩,
          by simpa [tupDstGprs] using hx.2.2.1⟩)


private theorem armKeepScr_singleton {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg Empty ArmCond) sig} (hk : armKeepScr code pas = true) :
    rs.length = 1 := by
  cases code with
  | addc _ | subb _ | umulw _ | smulw _ | unpair _ _ | prefetch _ =>
    rw [show armKeepScr _ pas = false from rfl] at hk; cases hk
  | _ => rfl

private theorem armKeepScr_dsts {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {dsts : Tup (PDst Reg Empty ArmCond) rs}
    (hk : armKeepScr code pas = true) :
    (∃ rd, tupDstGprs dsts = [rd]) ∨ tupDstGprs dsts = [] := by
  have hlen := armKeepScr_singleton hk
  rcases rs with _ | ⟨t0, _ | _⟩
  · cases hlen
  · rcases dsts with ⟨d, ⟨⟩⟩
    rcases d with r | v | f
    · exact .inl ⟨r, rfl⟩
    · exact v.elim
    · exact .inr rfl
  · cases hlen

private theorem armOpAddrScr_binFlags {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
    {sa sa' : Option (ScrAddr Reg)} (bk : ArmBinK) {code : OpCode [.bits n, .bits n] [.bits n]}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} (d : XReg) (vh : VariantHint)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {saOut : Option (ScrAddr Reg)} {va vb : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : (armBinOpFlagsScrIns scr bk n pa pb d vh).map
      (fun x => (emitClean x.1, x.2.1, x.2.2, sa')) = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ armScratch)
    (hd : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hres : P (armBinEval bk va vb, ()))
    (hso : (∃ rx, pa = .gpr (.reg rx) ∧ sa' = sa) ∨
      (bk = .mul ∧ ∃ rx, pb = .gpr (.reg rx) ∧ sa' = sa) ∨ sa' = none)
    (hbk : (code = .and (.bits n) → bk = .and) ∧ code ≠ .lshr (.bits n)) :
    armMach.FallsTo armCondReads h k c
        (tupDstGprs (ts := [.bits n]) ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n])
          ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s')
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) rvs ∧
          (armZeroExtOp code (pa, pb, ())
              ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) = true →
            AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (armBinEval bk va vb))) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch (some (.reg .X16))
          (killScrAddr (tupDstGprs (ts := [.bits n])
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n])) saOut) s' ∧
        (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval bk va vb) 0#n true))
      post := by
  obtain ⟨⟨ci, clob, scrOut⟩, hci, hceq⟩ := Option.map_eq_some_iff.mp hc; cases hceq
  have hmap : (armBinOpFlagsScrIns scr bk n pa pb d vh).map
      (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
      some (emitClean ci, clob, scrOut) := Option.map_eq_some_iff.mpr ⟨(ci, clob, scrOut), hci, rfl⟩
  refine (armOpScr_binFlags_spec bk (code := code) d vh hmap hargs hd hscr hpa hpb hres hbk).conseq
    fun sx ⟨hres', hm, hs, hx16, hfc⟩ hfr => ⟨hres', hm, hs, ?_, hfc⟩
  rcases hso with ⟨rx, rpa, rfl⟩ | ⟨hbk, rx, rpb, rfl⟩ | rfl
  · exact scrAddrOk_kill_reg hd hsa (hx16 (.inl ⟨rx, rpa⟩)) fun r hr hnr =>
      hfr.1 r (by simp [tupDstGprs, hr, hnr])
  · exact scrAddrOk_kill_reg hd hsa (hx16 (.inr ⟨hbk, rx, rpb⟩)) fun r hr hnr =>
      hfr.1 r (by simp [tupDstGprs, hr, hnr])
  · exact trivial

private theorem armAddrScr_pa_ok {n : Nat} (bk : ArmBinK)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (sa : Option (ScrAddr Reg)) :
    (∃ rx, pa = .gpr (.reg rx) ∧ (match pa with | .gpr (.reg _) => sa | _ => none) = sa) ∨
    (bk = .mul ∧ ∃ rx, pb = .gpr (.reg rx) ∧
      (match pa with | .gpr (.reg _) => sa | _ => none) = sa) ∨
    (match pa with | .gpr (.reg _) => sa | _ => none) = none := by
  cases pa with
  | gpr r => cases r with | reg rx => exact .inl ⟨rx, rfl, rfl⟩ | SP => exact .inr (.inr rfl)
  | _ => exact .inr (.inr rfl)

private theorem armAddrScr_mul_ok {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (sa : Option (ScrAddr Reg)) :
    (∃ rx, pa = .gpr (.reg rx) ∧
      (match pa, pb with | .gpr (.reg _), _ | _, .gpr (.reg _) => sa | _, _ => none) = sa) ∨
    (ArmBinK.mul = .mul ∧ ∃ rx, pb = .gpr (.reg rx) ∧
      (match pa, pb with | .gpr (.reg _), _ | _, .gpr (.reg _) => sa | _, _ => none) = sa) ∨
    (match pa, pb with | .gpr (.reg _), _ | _, .gpr (.reg _) => sa | _, _ => none) = none := by
  cases pa with
  | gpr r => cases r with
    | reg rx => exact .inl ⟨rx, rfl, rfl⟩
    | SP => cases pb with
      | gpr rb => cases rb with
        | reg ry => exact .inr (.inl ⟨rfl, ry, rfl, rfl⟩)
        | SP => exact .inr (.inr rfl)
      | _ => exact .inr (.inr rfl)
  | _ => cases pb with
    | gpr rb => cases rb with
      | reg ry => exact .inr (.inl ⟨rfl, ry, rfl, rfl⟩)
      | SP => exact .inr (.inr rfl)
    | _ => exact .inr (.inr rfl)

private theorem armOpAddrScr_fast_bin_wrap {h : Host} {k n : Nat}
    {code : OpCode [.bits n, .bits n] [.bits n]}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    {vs : Tup Val [.bits n, .bits n]} {rv : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hf : armMach.FallsTo armCondReads h k c
        (tupDstGprs (ts := [.bits n])
          ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s')
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) rvs ∧
          (armZeroExtOp code (pa, pb, ()) (.gpr (.reg d), ()) = true →
            AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) rv)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch (some (.reg .X16))
          (killScrAddr (tupDstGprs (ts := [.bits n])
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n])) saOut) s') post) :
    armMach.FallsTo armCondReads h k c
        (tupDstGprs (ts := [.bits n])
          ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s')
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) rvs ∧
          (∀ {t0 : Ty} {ht : [Ty.bits n] = [t0]} {rd},
            @Eq (Tup (PDst Reg Empty ArmCond) [Ty.bits n]) (.gpr (.reg d), ())
              (ht ▸ ((.gpr rd, ()) : Tup (PDst Reg Empty ArmCond) [t0])) →
            armGpr.zeroExtOp code (pa, pb, ()) (.gpr (.reg d), ()) = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa' pb' pd lf} {h1 : [Ty.bits n, Ty.bits n] = [Ty.bits w, Ty.bits w]}
              {h2 : [Ty.bits n] = [Ty.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            @Eq (Tup (PArg Reg Empty ArmCond) [Ty.bits n, Ty.bits n]) (pa, pb, ())
              (h1 ▸ ((pa', pb', ()) : Tup (PArg Reg Empty ArmCond) [Ty.bits w, Ty.bits w])) →
            @Eq (Tup (PDst Reg Empty ArmCond) [Ty.bits n]) (.gpr (.reg d), ())
              (h2 ▸ ((pd, ()) : Tup (PDst Reg Empty ArmCond) [Ty.bool])) →
            armGpr.cmpFlagsOut? co w pa' pb' pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch (some (.reg .X16))
          (killScrAddr (tupDstGprs (ts := [.bits n])
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n])) saOut) s') post :=
  hf.conseq fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩ _ =>
    ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
        rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
        have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
      fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩

private theorem armOpAddrScr_bin_fast {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
    {sa sa' : Option (ScrAddr Reg)} (bk : ArmBinK) {code : OpCode [.bits n, .bits n] [.bits n]}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} (d : XReg)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {saOut : Option (ScrAddr Reg)} {vs : Tup Val [.bits n, .bits n]}
    {P : Tup Val [.bits n] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : (armBinOpScrIns scr bk n pa pb d).map
      (fun x => (emitClean x.1, x.2.1, x.2.2, sa')) = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ armScratch)
    (hd : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hrel : TRel (armMach.PArgHolds s) (pa, pb, ()) vs)
    (hres : P (armBinEval bk vs.1 vs.2.1, ()))
    (hso : (∃ rx, pa = .gpr (.reg rx) ∧ sa' = sa) ∨
      (bk = .mul ∧ ∃ rx, pb = .gpr (.reg rx) ∧ sa' = sa) ∨ sa' = none)
    (hbk : (code = .and (.bits n) → bk = .and) ∧ code ≠ .lshr (.bits n)) :
    armMach.FallsTo armCondReads h k c
        (tupDstGprs (ts := [.bits n])
          ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s')
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) rvs ∧
          (∀ {t0 : Ty} {ht : [Ty.bits n] = [t0]} {rd},
            @Eq (Tup (PDst Reg Empty ArmCond) [Ty.bits n]) (.gpr (.reg d), ())
              (ht ▸ ((.gpr rd, ()) : Tup (PDst Reg Empty ArmCond) [t0])) →
            armGpr.zeroExtOp code (pa, pb, ()) (.gpr (.reg d), ()) = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa' pb' pd lf} {h1 : [Ty.bits n, Ty.bits n] = [Ty.bits w, Ty.bits w]}
              {h2 : [Ty.bits n] = [Ty.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            @Eq (Tup (PArg Reg Empty ArmCond) [Ty.bits n, Ty.bits n]) (pa, pb, ())
              (h1 ▸ ((pa', pb', ()) : Tup (PArg Reg Empty ArmCond) [Ty.bits w, Ty.bits w])) →
            @Eq (Tup (PDst Reg Empty ArmCond) [Ty.bits n]) (.gpr (.reg d), ())
              (h2 ▸ ((pd, ()) : Tup (PDst Reg Empty ArmCond) [Ty.bool])) →
            armGpr.cmpFlagsOut? co w pa' pb' pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch (some (.reg .X16))
          (killScrAddr (tupDstGprs (ts := [.bits n])
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n])) saOut) s') post := by
  obtain ⟨⟨ci, clob, scrOut⟩, hbi, hceq⟩ := Option.map_eq_some_iff.mp hc; cases hceq
  have hmap : (armBinOpScrIns scr bk n pa pb d).map
      (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
      some (emitClean ci, clob, scrOut) := Option.map_eq_some_iff.mpr ⟨(ci, clob, scrOut), hbi, rfl⟩
  refine armOpAddrScr_fast_bin_wrap (vs := vs) (post := post)
    ((armOpScr_bin_spec bk (code := code) d hmap hargs hd hscr
      (trel2_inv hrel).1 (trel2_inv hrel).2 hres hbk).conseq
      fun sx ⟨hres', hm, hs, hx16⟩ hfr => ⟨hres', hm, hs, ?_⟩)
  rcases hso with ⟨rx, rpa, rfl⟩ | ⟨hbk, rx, rpb, rfl⟩ | rfl
  · exact scrAddrOk_kill_reg hd hsa (hx16 (.inl ⟨rx, rpa⟩)) fun r hr hnr =>
      hfr.1 r (by simp [tupDstGprs, hr, hnr])
  · exact scrAddrOk_kill_reg hd hsa (hx16 (.inr ⟨hbk, rx, rpb⟩)) fun r hr hnr =>
      hfr.1 r (by simp [tupDstGprs, hr, hnr])
  · exact trivial

private theorem armOpAddrScr_fast_cmp {h : Host} {k n : Nat}
    {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    (o : CmpOp) {pa pb : PArg Reg Empty ArmCond (.bits n)}
    (dst : PDst Reg Empty ArmCond .bool)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {saOut : Option (ScrAddr Reg)} {vs : Tup Val [.bits n, .bits n]}
    {P : Tup Val [.bool] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : (armCmpOpScrIns scr o n pa pb dst).map (fun x =>
        (emitClean x.1, x.2.1, x.2.2, if armCmpKeepSa o n pa pb dst then sa else none)) =
      some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ armScratch)
    (hdsts : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hrel : TRel (armMach.PArgHolds s) (pa, pb, ()) vs)
    (hwp : (OpCode.cmp o (.bits n) .bool rfl).wp vs P) :
    armMach.FallsTo armCondReads h k c
        (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') (dst, ()) rvs ∧
          (∀ {t0 : Ty} {ht : [Ty.bool] = [t0]} {rd},
            @Eq (Tup (PDst Reg Empty ArmCond) [Ty.bool]) (dst, ())
              (ht ▸ ((.gpr rd, ()) : Tup (PDst Reg Empty ArmCond) [t0])) →
            armGpr.zeroExtOp (.cmp o (.bits n) .bool rfl) (pa, pb, ()) (dst, ()) = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa' pb' pd lf} {h1 : [Ty.bits n, Ty.bits n] = [Ty.bits w, Ty.bits w]}
              {h2 : [Ty.bool] = [Ty.bool]}
              {_he : OpCode.cmp o (.bits n) .bool rfl = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            @Eq (Tup (PArg Reg Empty ArmCond) [Ty.bits n, Ty.bits n]) (pa, pb, ())
              (h1 ▸ ((pa', pb', ()) : Tup (PArg Reg Empty ArmCond) [Ty.bits w, Ty.bits w])) →
            @Eq (Tup (PDst Reg Empty ArmCond) [Ty.bool]) (dst, ())
              (h2 ▸ ((pd, ()) : Tup (PDst Reg Empty ArmCond) [Ty.bool])) →
            armGpr.cmpFlagsOut? co w pa' pb' pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch (some (.reg .X16))
          (killScrAddr (tupDstGprs (ts := [.bool]) (dst, ())) saOut) s') post := by
  letI := h
  rcases vs with ⟨va, vb, ⟨⟩⟩
  obtain ⟨⟨ci, clob, scrOut⟩, hci, hceq⟩ := Option.map_eq_some_iff.mp hc
  cases hceq
  have hmap' : (armCmpOpScrIns scr o n pa pb dst).map
      (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
      some (emitClean ci, clob, scrOut) :=
    Option.map_eq_some_iff.mpr ⟨(ci, clob, scrOut), hci, rfl⟩
  refine (armOpScr_cmp_spec o dst hmap' hargs hdsts hscr (trel2_inv hrel).1 (trel2_inv hrel).2
    hwp).conseq fun sx ⟨hp, htr, hab, hfc, hm, hs, hx16⟩ hfr => ?_
  refine ⟨⟨((o.evalBits va vb, ()) : Tup Val [.bool]), hp, htr, fun {t0 ht rd} hdr _ => by
      cases ht; cases hdr; exact hab rd rfl,
      fun {co w pa' pb' pd lf} {h1 h2 _he} hpa hpb hl => by
        have hn : n = w := Ty.bits.inj (List.cons.inj h1).1
        subst hn; cases _he; cases hpa; cases hpb; exact hfc hl⟩, hm, hs, ?_⟩
  by_cases hkeep : armCmpKeepSa o n pa pb dst = true
  · have hkx := hx16 hkeep
    simp only [hkeep, ↓reduceIte]
    cases dst with
    | vec vr => exact vr.elim
    | flag _ =>
      rw [show tupDstGprs (ts := [.bool]) (.flag _, ()) = [] from rfl,
        show killScrAddr ([] : List Reg) sa = sa by
          cases sa with | none => rfl | some a => cases a <;> rfl]
      exact scrAddrOk_of_keeps hsa hkx fun r hr => hfr.1 r (by simp [tupDstGprs, hr])
    | gpr rd =>
      exact scrAddrOk_kill_reg (hdsts rd (by simp [tupDstGprs])) hsa hkx fun r hr hnr =>
        hfr.1 r (by simp [tupDstGprs, hr, hnr])
  · rw [ite_eq_right hkeep, show killScrAddr (tupDstGprs (ts := [.bool]) (dst, ())) none = none
      from rfl]
    trivial

private theorem armOpAddrScr_fast_sel {h : Host} {k n : Nat}
    {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {pc : PArg Reg Empty ArmCond .bool} {pa pb : PArg Reg Empty ArmCond (.bits n)} (d : XReg)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {saOut : Option (ScrAddr Reg)} {vs : Tup Val [.bool, .bits n, .bits n]}
    {P : Tup Val [.bits n] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : (armSelectOpScrIns scr n pc pa pb d).map (fun x =>
        (emitClean x.1, x.2.1, x.2.2, match pa with | .gpr (.reg _) => sa | _ => none)) =
      some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bool, .bits n, .bits n]) (pc, pa, pb, ()), r ∉ armScratch)
    (hdsts : ∀ r ∈ tupDstGprs (ts := [.bits n])
      ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]), r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hrel : TRel (armMach.PArgHolds s) (pc, pa, pb, ()) vs)
    (hwp : (OpCode.select (.bits n)).wp vs P) :
    armMach.FallsTo armCondReads h k c
        (tupDstGprs (ts := [.bits n])
          ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s')
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) rvs ∧
          (∀ {t0 : Ty} {ht : [Ty.bits n] = [t0]} {rd},
            @Eq (Tup (PDst Reg Empty ArmCond) [Ty.bits n]) (.gpr (.reg d), ())
              (ht ▸ ((.gpr rd, ()) : Tup (PDst Reg Empty ArmCond) [t0])) →
            armGpr.zeroExtOp (.select (.bits n)) (pc, pa, pb, ()) (.gpr (.reg d), ()) = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa' pb' pd lf} {h1 : [Ty.bool, Ty.bits n, Ty.bits n] = [Ty.bits w, Ty.bits w]}
              {h2 : [Ty.bits n] = [Ty.bool]}
              {_he : OpCode.select (.bits n) = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            @Eq (Tup (PArg Reg Empty ArmCond) [Ty.bool, Ty.bits n, Ty.bits n]) (pc, pa, pb, ())
              (h1 ▸ ((pa', pb', ()) : Tup (PArg Reg Empty ArmCond) [Ty.bits w, Ty.bits w])) →
            @Eq (Tup (PDst Reg Empty ArmCond) [Ty.bits n]) (.gpr (.reg d), ())
              (h2 ▸ ((pd, ()) : Tup (PDst Reg Empty ArmCond) [Ty.bool])) →
            armGpr.cmpFlagsOut? co w pa' pb' pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch (some (.reg .X16))
          (killScrAddr (tupDstGprs (ts := [.bits n])
            ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n])) saOut) s') post := by
  letI := h
  rcases vs with ⟨vc, va, vb, ⟨⟩⟩
  have hd := hdsts (.reg d) (by simp [tupDstGprs])
  have ⟨hpc, hpa, hpb⟩ := trel3_inv hrel
  obtain ⟨⟨ci, clob, scrOut⟩, hsi, hceq⟩ := Option.map_eq_some_iff.mp hc
  cases hceq
  have hmap' : (armSelectOpScrIns scr n pc pa pb d).map
      (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
      some (emitClean ci, clob, scrOut) :=
    Option.map_eq_some_iff.mpr ⟨(ci, clob, scrOut), hsi, rfl⟩
  refine (armOpScr_sel_spec d hmap' hargs hd hscr hpc hpa hpb hwp).conseq
    fun sx ⟨hp, htr, hz, hm, hs, hx16⟩ hfr => ?_
  refine ⟨⟨((if vc then va else vb, ()) : Tup Val [.bits n]), hp, htr,
    fun {t0 ht rd} hdr hz' => by cases ht; cases hdr; exact hz hz',
    fun {_ _ _ _ _ _} _ {h2} => by cases h2⟩, hm, hs, ?_⟩
  cases pa with
  | gpr r => cases r with
    | reg rx =>
      exact scrAddrOk_kill_reg hd hsa (hx16 ⟨rx, rfl⟩) fun r hr hnr =>
        hfr.1 r (by simp [tupDstGprs, hr, hnr])
    | SP => exact trivial
  | _ => exact trivial

private theorem armOpAddrScrFast_elim {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint}
    {res : List Directive × FlagMask × List (Reg × BitVec 64) × Option (ScrAddr Reg)}
    (hfast : armOpAddrScrFast? scr sa code pas dsts vh = some (some res))
    {Q : ∀ {sig rs}, OpCode sig rs → Tup (PArg Reg Empty ArmCond) sig →
      Tup (PDst Reg Empty ArmCond) rs → Prop}
    (hadd : ∀ n pa pb d, (armBinOpFlagsScrIns scr .add n pa pb d vh).map (fun x =>
      (emitClean x.1, x.2.1, x.2.2, match pa with | .gpr (.reg _) => sa | _ => none)) = some res →
      Q (.add (.bits n)) (pa, pb, ()) (.gpr (.reg d), ()))
    (hsub : ∀ n pa pb d, (armBinOpFlagsScrIns scr .sub n pa pb d vh).map (fun x =>
      (emitClean x.1, x.2.1, x.2.2, match pa with | .gpr (.reg _) => sa | _ => none)) = some res →
      Q (.sub (.bits n)) (pa, pb, ()) (.gpr (.reg d), ()))
    (hand : ∀ n pa pb d, (armBinOpFlagsScrIns scr .and n pa pb d vh).map (fun x =>
      (emitClean x.1, x.2.1, x.2.2, match pa with | .gpr (.reg _) => sa | _ => none)) = some res →
      Q (.and (.bits n)) (pa, pb, ()) (.gpr (.reg d), ()))
    (hmul : ∀ n pa pb d, (armBinOpScrIns scr .mul n pa pb d).map (fun x =>
      (emitClean x.1, x.2.1, x.2.2,
        match pa, pb with | .gpr (.reg _), _ | _, .gpr (.reg _) => sa | _, _ => none)) = some res →
      Q (.mul (.bits n)) (pa, pb, ()) (.gpr (.reg d), ()))
    (hor : ∀ n pa pb d, (armBinOpScrIns scr .or n pa pb d).map (fun x =>
      (emitClean x.1, x.2.1, x.2.2, match pa with | .gpr (.reg _) => sa | _ => none)) = some res →
      Q (.or (.bits n)) (pa, pb, ()) (.gpr (.reg d), ()))
    (hxor : ∀ n pa pb d, (armBinOpScrIns scr .xor n pa pb d).map (fun x =>
      (emitClean x.1, x.2.1, x.2.2, match pa with | .gpr (.reg _) => sa | _ => none)) = some res →
      Q (.xor (.bits n)) (pa, pb, ()) (.gpr (.reg d), ()))
    (hcmp : ∀ o n pa pb dst, (armCmpOpScrIns scr o n pa pb dst).map (fun x =>
      (emitClean x.1, x.2.1, x.2.2, if armCmpKeepSa o n pa pb dst then sa else none)) = some res →
      Q (.cmp o (.bits n) .bool rfl) (pa, pb, ()) (dst, ()))
    (hsel : ∀ n pc pa pb d, (armSelectOpScrIns scr n pc pa pb d).map (fun x =>
      (emitClean x.1, x.2.1, x.2.2, match pa with | .gpr (.reg _) => sa | _ => none)) = some res →
      Q (.select (.bits n)) (pc, pa, pb, ()) (.gpr (.reg d), ())) :
    Q code pas dsts := by
  cases code with
  | add t =>
    cases t <;> try cases hfast
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;>
      first | exact hadd _ pa pb d (Option.some.inj hfast) | cases hfast | exact vr.elim
  | sub t =>
    cases t <;> try cases hfast
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;>
      first | exact hsub _ pa pb d (Option.some.inj hfast) | cases hfast | exact vr.elim
  | «and» t =>
    cases t <;> try cases hfast
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;>
      first | exact hand _ pa pb d (Option.some.inj hfast) | cases hfast | exact vr.elim
  | mul t =>
    cases t <;> try cases hfast
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;>
      first | exact hmul _ pa pb d (Option.some.inj hfast) | cases hfast | exact vr.elim
  | «or» t =>
    cases t <;> try cases hfast
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;>
      first | exact hor _ pa pb d (Option.some.inj hfast) | cases hfast | exact vr.elim
  | xor t =>
    cases t <;> try cases hfast
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;>
      first | exact hxor _ pa pb d (Option.some.inj hfast) | cases hfast | exact vr.elim
  | cmp o t m hm =>
    subst hm; cases t <;> try cases hfast
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨dst, ⟨⟩⟩
    exact hcmp o _ pa pb dst (Option.some.inj hfast)
  | select t =>
    cases t <;> try cases hfast
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;>
      first | exact hsel _ pc pa pb d (Option.some.inj hfast) | cases hfast | exact vr.elim
  | _ => cases hfast

theorem armOpAddrScr_spec_aux {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hopSpec : ∀ {c' cl'}, armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (tupDstGprs dsts ++ armScratch) [] cl' s
        (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
            (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
                {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
              pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
              armGpr.cmpFlagsOut? co w pa pb pd = some lf →
              FlagCmpOk armMach armGpr s'
                (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
                (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
          armMach.mem s' = armMach.mem s) post)
    (hopZext : ∀ {t0} {ht : rs = [t0]} {rd c' cl'},
      dsts = ht ▸ (.gpr rd, ()) → armGpr.zeroExtOp code pas dsts = true →
      armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (rd :: armScratch) [] cl' s
        (fun s' => (∃ rv : Val t0, P (ht ▸ (rv, ())) ∧ AbiGprHolds (armMach.getGpr s' rd) t0 rv) ∧
          armMach.mem s' = armMach.mem s) post)
    (hc : armOpAddrScr scr sa code pas dsts vh = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armGpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            armGpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch (some (.reg .X16))
          (killScrAddr (tupDstGprs dsts) saOut) s') post := by
  dsimp only [armOpAddrScr] at hc
  cases hfast : armOpAddrScrFast? scr sa code pas dsts vh with
  | none =>
    letI := h; rw [hfast] at hc
    obtain ⟨⟨c', cl'⟩, hop, hq⟩ := Option.map_eq_some_iff.mp hc
    rcases hq with ⟨rfl, rfl, rfl, rfl⟩
    have hnotCmp : ∀ {co w} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
        code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) → False := by
      intro co w h1 h2 he; subst h1 h2 he
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨dst, ⟨⟩⟩; exact some_ne_none hfast
    by_cases hk : armKeepScr code pas = true
    · simp only [hk, ↓reduceIte]
      refine (armOpScr_keep_fallsTo hk hop hdsts hscr hrel hwp).conseq
        fun s' ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hx16⟩ hfr => ?_
      refine ⟨⟨rvs, hp, htr, hz, fun {co w pa pb pd lf} {h1 h2 _he} =>
        absurd _he (hnotCmp (co := co) (w := w) (h1 := h1) (h2 := h2))⟩, hm, hs, ?_⟩
      rcases armKeepScr_dsts hk with ⟨rd, hrd⟩ | hn
      · rw [hrd]
        exact scrAddrOk_kill_reg (hdsts rd (hrd ▸ List.mem_cons_self)) hsa hx16 fun r hrS hnr =>
          hfr.1 r (by rw [hrd]; simp [hrS, hnr])
      · rw [hn, show killScrAddr ([] : List Reg) sa = sa by
          cases sa with | none => rfl | some a => cases a <;> rfl]
        exact scrAddrOk_of_keeps hsa hx16 fun r hrS => hfr.1 r (by rw [hn]; simp [hrS])
    · simp only [hk, ↓reduceIte, Bool.false_eq_true]
      rw [show killScrAddr (tupDstGprs dsts) none = none from rfl]
      by_cases hz : ∃ t0, ∃ ht : rs = [t0], ∃ rd, dsts = ht ▸ (.gpr rd, ()) ∧
          armGpr.zeroExtOp code pas dsts = true
      · rcases hz with ⟨t0, ht, rd, rfl, hz0⟩; subst ht
        exact (@hopZext t0 rfl rd _ _ rfl hz0 hop).conseq fun s' ⟨⟨rv, hp, hab⟩, hm⟩ _ => by
          refine ⟨⟨(rv, ()), hp, .cons hab.toGprHolds .nil, fun {t0' ht' rd'} hrd' _ => ?_,
            fun {co w pa pb pd lf} {h1 h2 _he} =>
              absurd _he (hnotCmp (co := co) (w := w) (h1 := h1) (h2 := h2))⟩, hm, scrOk_nil s',
            trivial⟩
          obtain rfl : t0 = t0' := (List.cons.inj ht').1; cases hrd'; exact hab
      · exact (hopSpec hop).conseq fun s' ⟨⟨rvs, hp, htr, hfc⟩, hm⟩ _ =>
          ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz0 => absurd ⟨t0, ht, rd, hdr, hz0⟩ hz,
            fun {co w pa pb pd lf} {h1 h2 _he} hp' hd' hl' =>
              @hfc co w pa pb pd lf h1 h2 _he hp' hd' hl'⟩, hm, scrOk_nil s', trivial⟩
  | some res =>
    rw [hfast] at hc; subst hc
    exact armOpAddrScrFast_elim (Q := fun {sig' rs'} code' pas' dsts' =>
        ∀ (vs' : Tup Val sig') (P' : Tup Val rs' → Prop),
          (∀ r ∈ tupArgGprs pas', r ∉ armScratch) → (∀ r ∈ tupDstGprs dsts', r ∉ armScratch) →
          TRel (armMach.PArgHolds s) pas' vs' → code'.wp vs' P' →
          armMach.FallsTo armCondReads h k c (tupDstGprs dsts' ++ armScratch) [] clob s
            (fun s' => (∃ rvs, P' rvs ∧ TRel (armMach.PDstHolds s') dsts' rvs ∧
                (∀ {t0} {ht : rs' = [t0]} {rd}, dsts' = ht ▸ (.gpr rd, ()) →
                  armGpr.zeroExtOp code' pas' dsts' = true →
                  AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
                (∀ {co w pa pb pd lf} {h1 : sig' = [.bits w, .bits w]} {h2 : rs' = [.bool]}
                    {_he : code' = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
                  pas' = h1 ▸ (pa, pb, ()) → dsts' = h2 ▸ (pd, ()) →
                  armGpr.cmpFlagsOut? co w pa pb pd = some lf →
                  FlagCmpOk armMach armGpr s'
                    (if lf then (h1 ▸ vs').1 else (h1 ▸ vs').2.1)
                    (if lf then (h1 ▸ vs').2.1 else (h1 ▸ vs').1) false)) ∧
              armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
              ScrAddrOk armMach armScratch (some (.reg .X16))
                (killScrAddr (tupDstGprs dsts') saOut) s') post) hfast
      (fun n pa pb d hm vs' _ hargs' hdsts' hrel' hwp' =>
        armOpAddrScr_fast_bin_wrap ((armOpAddrScr_binFlags .add (code := .add (.bits n)) d vh hm
          hargs' (hdsts' (.reg d) List.mem_cons_self) hscr hsa (trel2_inv hrel').1
          (trel2_inv hrel').2 hwp' (armAddrScr_pa_ok .add pa pb sa)
          ⟨fun h => (by cases h), fun h => (by cases h)⟩).conseq
            fun _ hx _ => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩))
      (fun n pa pb d hm vs' _ hargs' hdsts' hrel' hwp' =>
        armOpAddrScr_fast_bin_wrap ((armOpAddrScr_binFlags .sub (code := .sub (.bits n)) d vh hm
          hargs' (hdsts' (.reg d) List.mem_cons_self) hscr hsa (trel2_inv hrel').1
          (trel2_inv hrel').2 hwp' (armAddrScr_pa_ok .sub pa pb sa)
          ⟨fun h => (by cases h), fun h => (by cases h)⟩).conseq
            fun _ hx _ => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩))
      (fun n pa pb d hm vs' _ hargs' hdsts' hrel' hwp' =>
        armOpAddrScr_fast_bin_wrap ((armOpAddrScr_binFlags .and (code := .and (.bits n)) d vh hm
          hargs' (hdsts' (.reg d) List.mem_cons_self) hscr hsa (trel2_inv hrel').1
          (trel2_inv hrel').2 hwp' (armAddrScr_pa_ok .and pa pb sa)
          ⟨fun _ => rfl, fun h => (by cases h)⟩).conseq
            fun _ hx _ => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩))
      (fun n pa pb d hm vs' _ hargs' hdsts' hrel' hwp' =>
        armOpAddrScr_bin_fast .mul (code := .mul (.bits n)) d hm hargs'
          (hdsts' (.reg d) List.mem_cons_self) hscr hsa hrel' hwp' (armAddrScr_mul_ok pa pb sa)
          ⟨fun h => (by cases h), fun h => (by cases h)⟩)
      (fun n pa pb d hm vs' _ hargs' hdsts' hrel' hwp' =>
        armOpAddrScr_bin_fast .or (code := .or (.bits n)) d hm hargs'
          (hdsts' (.reg d) List.mem_cons_self) hscr hsa hrel' hwp' (armAddrScr_pa_ok .or pa pb sa)
          ⟨fun h => (by cases h), fun h => (by cases h)⟩)
      (fun n pa pb d hm vs' _ hargs' hdsts' hrel' hwp' =>
        armOpAddrScr_bin_fast .xor (code := .xor (.bits n)) d hm hargs'
          (hdsts' (.reg d) List.mem_cons_self) hscr hsa hrel' hwp' (armAddrScr_pa_ok .xor pa pb sa)
          ⟨fun h => (by cases h), fun h => (by cases h)⟩)
      (fun o n pa pb dst hm _ _ hargs' hdsts' hrel' hwp' =>
        armOpAddrScr_fast_cmp o dst hm hargs' hdsts' hscr hsa hrel' hwp')
      (fun n pc pa pb d hm _ _ hargs' hdsts' hrel' hwp' =>
        armOpAddrScr_fast_sel d hm hargs' hdsts' hscr hsa hrel' hwp')
      vs P hargs hdsts hrel hwp

theorem armOpScr_spec_aux {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hopSpec : ∀ {c' cl'}, armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (tupDstGprs dsts ++ armScratch) [] cl' s
        (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
            (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
                {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
              pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
              armGpr.cmpFlagsOut? co w pa pb pd = some lf →
              FlagCmpOk armMach armGpr s'
                (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
                (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
          armMach.mem s' = armMach.mem s) post)
    (hopZext : ∀ {t0} {ht : rs = [t0]} {rd c' cl'},
      dsts = ht ▸ (.gpr rd, ()) → armGpr.zeroExtOp code pas dsts = true →
      armOp code pas dsts vh = some (c', cl') →
      armMach.FallsTo armCondReads h k c' (rd :: armScratch) [] cl' s
        (fun s' => (∃ rv : Val t0, P (ht ▸ (rv, ())) ∧ AbiGprHolds (armMach.getGpr s' rd) t0 rv) ∧
          armMach.mem s' = armMach.mem s) post)
    (hc : armOpScr scr code pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s) (hrel : TRel (armMach.PArgHolds s) pas vs)
    (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armGpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            armGpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk armMach armGpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s') post := by
  letI := h
  obtain ⟨⟨c', cl', scr', sa'⟩, ha, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact (armOpAddrScr_spec_aux hopSpec (fun {t0} {ht} {rd c'' cl''} => @hopZext t0 ht rd c'' cl'')
    ha hargs hdsts hscr trivial hrel hwp).conseq
    fun _ ⟨h1, hm, hs, _⟩ _ => ⟨h1, hm, hs⟩

theorem armOpAddrScr_noLab {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    (hc : armOpAddrScr scr sa code pas dsts vh = some (c, clob, scrOut, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  dsimp only [armOpAddrScr] at hc
  cases hfast : armOpAddrScrFast? scr sa code pas dsts vh with
  | none =>
    rw [hfast] at hc; obtain ⟨⟨ci, cl⟩, hop, rfl, _, _, _⟩ := Option.map_eq_some_iff.mp hc
    exact emitCleanPair_noLab hop l
  | some res =>
    rw [hfast] at hc; subst hc
    have hmap {x : Option (List Instr × FlagMask × List (Reg × BitVec 64))}
        {sa' : Option (ScrAddr Reg)}
        (h : x.map (fun y => (emitClean y.1, y.2.1, y.2.2, sa')) = some (c, clob, scrOut, saOut)) :
        Kraken.Directive.label l ∉ c := by
      obtain ⟨⟨ci, _, _⟩, _, rfl, _, _, _⟩ := Option.map_eq_some_iff.mp h
      exact emitClean_noLab ci l
    exact armOpAddrScrFast_elim (Q := fun _ _ _ => Kraken.Directive.label l ∉ c) hfast
      (fun _ _ _ _ h => hmap h) (fun _ _ _ _ h => hmap h) (fun _ _ _ _ h => hmap h)
      (fun _ _ _ _ h => hmap h) (fun _ _ _ _ h => hmap h) (fun _ _ _ _ h => hmap h)
      (fun _ _ _ _ _ h => hmap h) (fun _ _ _ _ _ h => hmap h)

theorem armOpScr_noLab {scr : List (Reg × BitVec 64)} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {dsts : Tup (PDst Reg Empty ArmCond) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hc : armOpScr scr code pas dsts vh = some (c, clob, scrOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  obtain ⟨⟨c', cl', scr', sa'⟩, ha, rfl, _, _⟩ := Option.map_eq_some_iff.mp hc
  exact armOpAddrScr_noLab ha l

/-! ## 3. Scratch-Address ALU Zero-Out (`ADDS`/`SUBS`/`ANDS`, `opAddrScr_aluZero_spec`) -/

theorem armOpAddrScr_aluZero_spec {fn} {h : Host} {k : Nat}
    {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {sig : List Ty} {w : Nat} {code : OpCode sig [.bits w]}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {pd : PDst Reg Empty ArmCond (.bits w)}
    {eqNe : Bool} {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    {vs : Tup Val sig} {P : Tup Val [.bits w] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hf : armGpr.opAddrScr? = some fn)
    (hfl : armGpr.aluZeroOut? w code pd = some eqNe) (hcl : clob ≠ FlagMask.none)
    (hc0 : fn scr sa code pas (pd, ()) vh = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (_hdst : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hvs : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armGpr.condReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ armMach.PDstHolds s' (.bits w) pd rv ∧
          (∀ rd, w = 32 → pd = .gpr rd →
            armGpr.zeroUpper32Op code pas (.gpr rd, ()) = true →
            armMach.getGpr s' rd = rv.setWidth 64) ∧
          FlagCmpOk armMach armGpr s' rv 0#w eqNe) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr pd.gprs saOut) s') post := by
  letI := h
  cases hf
  have mkBin : ∀ (bk : ArmBinK) {code' : OpCode [.bits w, .bits w] [.bits w]}
      {pas' : Tup (PArg Reg Empty ArmCond) [.bits w, .bits w]} {d : XReg}
      {vs' : Tup Val [.bits w, .bits w]},
      (armBinOpFlagsScrIns scr bk w pas'.1 pas'.2.1 d vh).map
        (fun x => (emitClean x.1, x.2.1, x.2.2,
          match pas'.1 with | .gpr (.reg _) => sa | _ => none)) = some (c, clob, scrOut, saOut) →
      (∀ r ∈ tupArgGprs pas', r ∉ armScratch) → (XRegOrSp.reg d ∉ armScratch) →
      TRel (armMach.PArgHolds s) pas' vs' → P (armBinEval bk vs'.1 vs'.2.1, ()) →
      (w = 32 → armZeroExtOp code' pas' (.gpr (.reg d), ()) = true) →
      ((code' = .and (.bits w) → bk = .and) ∧ code' ≠ .lshr (.bits w)) →
      armMach.FallsTo armGpr.condReads h k c
          ((@PDst.gpr Reg Empty ArmCond (.bits w) (.reg d)).gprs ++ armScratch) [] clob s
        (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧
            armMach.PDstHolds s' (.bits w) (.gpr (.reg d)) rv ∧
            (∀ rd, w = 32 → (@PDst.gpr Reg Empty ArmCond (.bits w) (.reg d)) = .gpr rd →
              armGpr.zeroUpper32Op code' pas' (.gpr rd, ()) = true →
              armMach.getGpr s' rd = rv.setWidth 64) ∧
            FlagCmpOk armMach armGpr s' rv 0#w true) ∧
          armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
          ScrAddrOk armMach armScratch (some (.reg .X16))
            (killScrAddr ((@PDst.gpr Reg Empty ArmCond (.bits w) (.reg d)).gprs) saOut) s')
        post := fun bk {code'} {pas'} {d} {vs'} hbi hargs' hd hvs' hP hzu32 hbk => by
    rcases pas' with ⟨pa, pb, ⟨⟩⟩; rcases vs' with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hvs'
    refine (armOpAddrScr_binFlags bk (code := code') d vh hbi hargs' hd hscr hsa hpa hpb
      (P := fun rvs => rvs = (armBinEval bk va vb, ())) rfl
      (armAddrScr_pa_ok bk pa pb sa) hbk).conseq
        fun s' ⟨⟨rvs, hPr, htr, hzb⟩, hm, hsc, hsa', hfc⟩ _ => ?_
    cases hPr; rcases htr with _ | ⟨hgh, _⟩
    exact ⟨⟨armBinEval bk va vb, hP, hgh, fun rd hw32 hrd _ => by
      cases hrd; exact (hzb (hzu32 hw32)).2, hfc hcl⟩, hm, hsc, hsa'⟩
  exact armAluZeroOut_elim (Q := fun {sig'} code' pd' eqNe' =>
      ∀ (pas' : Tup (PArg Reg Empty ArmCond) sig') (vs' : Tup Val sig'),
        armOpAddrScr scr sa code' pas' (pd', ()) vh = some (c, clob, scrOut, saOut) →
        (∀ r ∈ tupArgGprs pas', r ∉ armScratch) → (∀ r ∈ pd'.gprs, r ∉ armScratch) →
        TRel (armMach.PArgHolds s) pas' vs' → code'.wp vs' P →
        armMach.FallsTo armGpr.condReads h k c (pd'.gprs ++ armScratch) [] clob s
          (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ armMach.PDstHolds s' (.bits w) pd' rv ∧
              (∀ rd, w = 32 → pd' = .gpr rd →
                armGpr.zeroUpper32Op code' pas' (.gpr rd, ()) = true →
                armMach.getGpr s' rd = rv.setWidth 64) ∧
              FlagCmpOk armMach armGpr s' rv 0#w eqNe') ∧
            armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
            ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr pd'.gprs saOut) s') post)
    hfl
    (fun d pas' vs' hc0' hargs' hdst' hvs' hwp' =>
      mkBin .add (code' := .add (.bits w)) hc0' hargs' (hdst' (.reg d) List.mem_cons_self) hvs' hwp'
        (fun hw32 => by subst hw32; rfl) ⟨fun h => (by cases h), fun h => (by cases h)⟩)
    (fun d pas' vs' hc0' hargs' hdst' hvs' hwp' =>
      mkBin .sub (code' := .sub (.bits w)) hc0' hargs' (hdst' (.reg d) List.mem_cons_self) hvs' hwp'
        (fun hw32 => by subst hw32; rfl) ⟨fun h => (by cases h), fun h => (by cases h)⟩)
    (fun d pas' vs' hc0' hargs' hdst' hvs' hwp' =>
      mkBin .and (code' := .and (.bits w)) hc0' hargs' (hdst' (.reg d) List.mem_cons_self) hvs' hwp'
        (fun hw32 => by subst hw32; rfl) ⟨fun _ => rfl, fun h => (by cases h)⟩)
    pas vs hc0 hargs _hdst hvs hwp

/-! ## 4. Narrow `sub` 32-bit Zero-Extension Specs (`OPT-13`) -/

private theorem armSubImm32_wp [Host] {m : Nat} (hm : m = 8 ∨ m = 16) (d x : XReg)
    (c : BitVec m) (hclt : c.toNat < 4096) (hd : XRegOrSp.reg d ∉ armScratch)
    (s : MachineData) {ei : ExtOrImmReg}
    (hei : armImm12? c = some ei) :
    _root_.Program.wp
      (emitClean [armIselInsI (.SUB_e (.low (.reg d) .W32) (.low (.reg x) .W32) ei)])
      (fun s' =>
        (armMach.getGpr s' (.reg d)).setWidth 32 =
          (armMach.getGpr s (.reg x)).setWidth 32 - c.setWidth 32 ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
        ∀ r ∈ armScratch, armMach.getGpr s' r = armMach.getGpr s r) (fun _ _ => False) s := by
  have hm64 : m ≤ 64 := by rcases hm with rfl | rfl <;> decide
  have _ := hclt
  rw [emitClean_cons, emitClean_nil]
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr s d
      (((s.regs.getXReg x).toBitVec.setWidth 32 - c.setWidth 32).setWidth 64))
    fun {_} p next jmp Q hk => by
      have himm := armImm12_some hm64 hei .W32 p s.regs
      dsimp only [ExtOrImmReg.interp] at himm
      simp only [t_step_simp] at himm ⊢
      rw [himm]
      simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      exact hk _ rfl) ?_
  rintro s' rfl
  refine ⟨?_, rfl, frame_wr d _ List.mem_cons_self maskNone, fun r hr => ?_⟩
  · simp only [get_reg, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  · cases r with
    | SP => simp [get_sp, Reg64s.SP_setXReg]
    | reg xr =>
      have hdx : d ≠ xr := fun e => hd (e ▸ hr)
      exact congrArg UInt64.toBitVec (Reg64s.getXReg_setXReg_of_ne _ _ _ _ hdx)

private theorem armSubImm12_eq {m : Nat} (c : BitVec m) (hclt : c.toNat < 4096) :
    armImm12? c = some (.imm { imm := .int64 (Int64.ofNat c.toNat), shift := .S0 }) := by
  have hblt : Nat.blt c.toNat 4096 = true := Nat.blt_eq.mpr hclt
  dsimp only [armImm12?]; simp [hblt]
private theorem armSubImmNarrow_eq {scr : List (Reg × BitVec 64)} {m : Nat} (hm : m = 8 ∨ m = 16)
    (d x : XReg) (c : BitVec m) (hclt : c.toNat < 4096) (vh : VariantHint) :
    armBinOpFlagsScrIns scr .sub m (.gpr (.reg x)) (.imm c) d vh =
      some ([armIselInsI (.SUB_e (.low (.reg d) .W32) (.low (.reg x) .W32)
        (.imm { imm := .int64 (Int64.ofNat c.toNat), shift := .S0 }))], maskNone, scr) := by
  have hmnot : (m == 32 || m == 64) = false := by rcases hm with rfl | rfl <;> rfl
  have hmw : armWidthOf m = .W32 := by rcases hm with rfl | rfl <;> rfl
  have hmem : [8, 16, 32, 64].contains m = true := by rcases hm with rfl | rfl <;> rfl
  have hei := armSubImm12_eq c hclt; delta armBinOpFlagsScrIns armBinOpScrIns armAddSubImmI?
  simp only [hmnot, Bool.not_false, Bool.false_or, Bool.true_or, ↓reduceIte, hmem, Bool.not_true,
    Bool.false_eq_true, hei]; rw [hmw]
private theorem armSubImmNarrow_sp_none {scr : List (Reg × BitVec 64)} {m : Nat}
    (hm : m = 8 ∨ m = 16) (d : XReg) (c : BitVec m) (vh : VariantHint) :
    armBinOpFlagsScrIns scr .sub m (.gpr .SP) (.imm c) d vh = none := by
  rcases hm with rfl | rfl <;> rfl
theorem armOp_sub_zext32 (_ : armGpr.widenZextCmp = true) {h : Host} {k m : Nat}
    {rx : Reg} {c : BitVec m} {rd : Reg} {vh : VariantHint} {code : List Directive}
    {clob : FlagMask} {vx : BitVec m} {s : MachineData} {post : MachineState → Prop}
    (hm : m = 8 ∨ m = 16) (hclt : c.toNat < 4096) (_hrx : rx ∉ armScratch)
    (hrd : rd ∉ armScratch)
    (hop : armGpr.op (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh = some (code, clob))
    (_hvx : GprHolds (armMach.getGpr s rx) (.bits m) vx) :
    armMach.FallsTo armGpr.condReads h k code (rd :: armScratch) [] clob s
      (fun s' =>
        (armMach.getGpr s' rd).setWidth 32 = (armMach.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h; cases rd with | SP => exact none_ne_some hop | reg d => cases rx with
    | SP =>
      obtain ⟨ci, hop', _⟩ := emitCleanPair_eq_some.mp hop
      change (armBinOpFlagsScrIns [] .sub m (.gpr .SP) (.imm c) d vh).map
        (fun x => (x.1, x.2.1)) = some (ci, clob) at hop'
      rw [armSubImmNarrow_sp_none hm d c vh] at hop'; exact none_ne_some hop'
    | reg x =>
      obtain ⟨ci, hop', rfl⟩ := emitCleanPair_eq_some.mp hop
      change (armBinOpFlagsScrIns [] .sub m (.gpr (.reg x)) (.imm c) d vh).map
        (fun x => (x.1, x.2.1)) = some (ci, clob) at hop'
      rw [armSubImmNarrow_eq hm d x c hclt vh] at hop'; rcases Option.some.inj hop' with ⟨rfl, rfl⟩
      exact armFallsTo_of_wp (armWp_mono
        (armSubImm32_wp hm d x c hclt hrd s (armSubImm12_eq c hclt))
        fun _ hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1⟩)
theorem armOpAddrScr_sub_zext32 (_ : armGpr.widenZextCmp = true) {fn} {h : Host} {k : Nat}
    {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)} {m : Nat} {rx : Reg}
    {c : BitVec m} {rd : Reg} {vh : VariantHint} {code : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)} {vx : BitVec m}
    {s : MachineData} {post : MachineState → Prop}
    (hf : armGpr.opAddrScr? = some fn) (hm : m = 8 ∨ m = 16) (hclt : c.toNat < 4096)
    (_hrx : rx ∉ armScratch) (hrd : rd ∉ armScratch)
    (hop : fn scr sa (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh =
      some (code, clob, scrOut, saOut))
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (_hvx : GprHolds (armMach.getGpr s rx) (.bits m) vx) :
    armMach.FallsTo armGpr.condReads h k code (rd :: armScratch) [] clob s
      (fun s' =>
        (armMach.getGpr s' rd).setWidth 32 = (armMach.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h; cases hf; cases rd with | SP => exact none_ne_some hop | reg d => cases rx with
    | SP =>
      change (armBinOpFlagsScrIns scr .sub m (.gpr .SP) (.imm c) d vh).map
        (fun x => (emitClean x.1, x.2.1, x.2.2, none)) =
        some (code, clob, scrOut, saOut) at hop
      rw [armSubImmNarrow_sp_none hm d c vh] at hop; exact none_ne_some hop
    | reg x =>
      change (armBinOpFlagsScrIns scr .sub m (.gpr (.reg x)) (.imm c) d vh).map
        (fun x => (emitClean x.1, x.2.1, x.2.2, sa)) =
        some (code, clob, scrOut, saOut) at hop
      rw [armSubImmNarrow_eq hm d x c hclt vh] at hop
      rcases Option.some.inj hop with ⟨rfl, rfl, rfl, rfl⟩
      refine armFallsTo_of_wp (armWp_mono
        (armSubImm32_wp hm d x c hclt hrd s (armSubImm12_eq c hclt)) fun _ hx => ?_)
      exact ⟨⟨hx.1, hx.2.1, scrOk_of_keeps hscr hx.2.2.2,
        scrAddrOk_kill_reg hrd hsa (hx.2.2.2 (.reg .X16) x16_mem_scratch)
          fun r hr hnr => hx.2.2.1.1 r (by simp [hr, hnr])⟩, hx.2.2.1⟩
theorem armOpScr_sub_zext32 (hw : armGpr.widenZextCmp = true) {fn} {h : Host} {k : Nat}
    {scr : List (Reg × BitVec 64)} {m : Nat} {rx : Reg} {c : BitVec m} {rd : Reg}
    {vh : VariantHint} {code : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {vx : BitVec m} {s : MachineData} {post : MachineState → Prop}
    (hf : armGpr.opScr? = some fn) (hm : m = 8 ∨ m = 16) (hclt : c.toNat < 4096)
    (hrx : rx ∉ armScratch) (hrd : rd ∉ armScratch)
    (hop : fn scr (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh =
      some (code, clob, scrOut))
    (hscr : ScrOk armMach armScratch scr s) (hvx : GprHolds (armMach.getGpr s rx) (.bits m) vx) :
    armMach.FallsTo armGpr.condReads h k code (rd :: armScratch) [] clob s
      (fun s' =>
        (armMach.getGpr s' rd).setWidth 32 = (armMach.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s') post := by
  cases hf; obtain ⟨⟨c0, cl0, s0, sa0⟩, hop', hmk⟩ := Option.map_eq_some_iff.mp hop
  rcases Prod.mk.inj hmk with ⟨rfl, hmk'⟩; rcases Prod.mk.inj hmk' with ⟨rfl, rfl⟩
  exact (armOpAddrScr_sub_zext32 hw rfl hm hclt hrx hrd hop' hscr (sa := none) trivial hvx).conseq
    fun _ hx _ => ⟨hx.1, hx.2.1, hx.2.2.1⟩
theorem armJnzGprInv_nonpair (r : Reg) (inv : Bool) (l : Sym) :
    NonPair (armJnzGprInv r inv l).1 := by
  dsimp only [armJnzGprInv]; cases r with
  | reg _ =>
    refine NonPair.of_emitClean (by cases inv <;> simp)
      (fun i hi => by cases inv <;> simp [armJnzBit0I] at hi <;> subst hi <;> rfl)
      (by cases inv <;> rfl)
  | SP =>
    refine NonPair.of_emitClean (by cases inv <;> simp)
      (fun i hi => by
        cases inv <;> simp [armIselMovToXI, armJnzBit0I] at hi <;> rcases hi with rfl | rfl <;> rfl)
      (by cases inv <;> rfl)

end LeanQbe.T.Arm64
