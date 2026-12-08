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

open LeanQbe.T

private theorem bool_getLsbD_zero' {v : BitVec 64} {b : Bool}
    (hb : GprHolds v .bool b) : (v.setWidth 32).getLsbD 0 = b := by
  simp only [GprHolds] at hb
  have h0 : (v.setWidth 32).getLsbD 0 = (v.setWidth 8).getLsbD 0 := by simp
  rw [h0, hb]
  cases b <;> decide

/-- Label-freedom of `armJnzGprInv`. -/
theorem armJnzGprInv_noLab (r : Reg) (inv : Bool) (tgt l : Sym) :
    Kraken.Directive.label l ∉ (armJnzGprInv r inv tgt).1 :=
  emitClean_noLab _ l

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
  dsimp only [armGpr] at hfn
  cases hfn
  letI := h
  have hl' : Labels.label! l = Host.addrOf j := hl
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
  dsimp only [armGpr, armBoolFlagOut, armOp] at hfl hc0
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  cases pd with
  | vec v => exact v.elim
  | flag _ => simp at hfl
  | gpr r => cases r with
    | SP => simp at hfl
    | reg d =>
      cases code with
      | copy =>
        rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
        cases pa with
        | gpr _ | imm _ => cases hfl
        | vec v => exact v.elim
        | flag cf =>
          cases hfl
          dsimp only [armOpIns, armBoolOpIns] at hc
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          have hcond : cnd.interp s.status = va := (trel1_inv hvs)
          dsimp only [OpCode.wp] at hwp
          refine armFallsTo_of_wp ?_
          simp only [emitClean_cons, emitClean_nil]
          refine armWp_mono (armCset64_wp d cnd s) ?_
          rintro s' rfl
          refine ⟨⟨⟨va, hwp, ?_, hcond⟩, rfl⟩, ?_⟩
          · simp only [Machine.PDstHolds, GprHolds, get_wr_same, hcond]; cases va <;> rfl
          · exact frame_wr d _ List.mem_cons_self maskNone
      | not =>
        rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
        cases pa with
        | gpr _ | imm _ => cases hfl
        | vec v => exact v.elim
        | flag cf =>
          cases hfl
          dsimp only [armOpIns, armBoolOpIns] at hc
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          have hcond : cf.interp s.status = va := (trel1_inv hvs)
          have hneg : (armNegCond cf).interp s.status = !va := by
            rw [armNegCond_interp, hcond]
          dsimp only [OpCode.wp] at hwp
          refine armFallsTo_of_wp ?_
          simp only [emitClean_cons, emitClean_nil]
          refine armWp_mono (armCset64_wp d (armNegCond cf) s) ?_
          rintro s' rfl
          refine ⟨⟨⟨!va, hwp, ?_, hneg⟩, rfl⟩, ?_⟩
          · simp only [Machine.PDstHolds, GprHolds, get_wr_same, hneg]; cases va <;> rfl
          · exact frame_wr d _ List.mem_cons_self maskNone
      | _ => cases hfl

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
  dsimp only [armGpr, armOp] at hfl hc0 ⊢
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  dsimp only [armOpIns] at hc
  have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_left _ hr)
  have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_right _ hr)
  have hdst' : ∀ r ∈ tupDstGprs (ts := [.bool]) (pd, ()), r ∉ armScratch := by
    simpa [tupDstGprs] using hdst
  refine armFallsTo_of_wp (armWp_mono (armCmpOp_wp co pa pb pd hc hga hgb hdst' hpa hpb) ?_)
  rintro s' ⟨hpd, hfc, hdm, hfr⟩
  rw [show tupDstGprs (ts := [.bool]) (pd, ()) = pd.gprs by simp [tupDstGprs]] at hfr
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
    cases neg <;> simp only [Function.comp_def, armCmpCond, Option.some.injEq] at hcc <;>
      exact hcc.symm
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

theorem flagCmpOk_eqNe_of_status_z {s' : MachineData} {n : Nat} {rv : BitVec n}
    (hz : s'.status.z = (rv == 0#n)) : FlagCmpOk armMach armGpr s' rv 0#n true := by
  intro co cnd hco hcc
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hco
  rcases hco with rfl | rfl <;>
    (simp only at hcc; cases hcc;
     simpa [Machine.evalCond, armMach, ArmCond.interp, ArmCond.toKraken, CondCode.interp,
       armCmpCond, CmpOp.evalBits] using (by first | exact hz | exact congrArg not hz))

theorem armBinDirFlags_wp [Host] (k : ArmBinK) (hk : k = .add ∨ k = .sub ∨ k = .and)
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

theorem armAddSubImmFlagsI_wp [Host] {n : Nat} (hn : n = 32 ∨ n = 64) (isSub : Bool)
    (d rx : XReg) (c : BitVec n) {dir : Instr}
    (h : armAddSubImmFlagsI? isSub (armWidthOf n) d rx c = some dir) (s : MachineData) :
    let vx := (s.regs.getXReg rx).toBitVec.setWidth n
    let res := if isSub then vx - c else vx + c
    _root_.Program.wp [Kraken.Directive.instr dir] (fun s' =>
      s'.regs = (wr s d (res.setWidth 64)).regs ∧
      s'.dmem = s.dmem ∧
      s'.status.z = (res == 0#n)) (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn with rfl | rfl <;> decide
  have step_imm : ∀ (isSub' : Bool) (c' : BitVec n) (ei : ExtOrImmReg),
      armImm12? c' = some ei →
      let vx := (s.regs.getXReg rx).toBitVec.setWidth n
      let res := if isSub' then vx - c' else vx + c'
      _root_.Program.wp [Kraken.Directive.instr (armIselInsI (if isSub' then
        .SUBS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei
        else .ADDS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei))] (fun s' =>
        s'.regs = (wr s d (res.setWidth 64)).regs ∧
        s'.dmem = s.dmem ∧
        s'.status.z = (res == 0#n)) (fun _ _ => False) s := by
    intro isSub' c' ei hei
    refine armDirFallsTo_wp fun {_} p next jmp Q hkQ => ?_
    have himm := armImm12_some hn64 hei (armWidthOf n) p s.regs
    dsimp only [ExtOrImmReg.interp] at himm
    rcases hn with rfl | rfl <;> cases isSub' <;>
      (simp only [↓reduceIte, Bool.false_eq_true, t_step_simp, armWidthOf] at himm ⊢;
       rw [himm];
       simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq,
         StatusFlags.adds, StatusFlags.subs, StatusFlags.from_result, BitVec.zero];
       exact hkQ _ ⟨rfl, rfl, rfl⟩)
  dsimp only [armAddSubImmFlagsI?] at h
  cases h1 : armImm12? c with
  | some ei =>
    simp only [h1, Option.some.injEq] at h; subst h
    exact step_imm isSub c ei h1
  | none =>
    cases h2 : armImm12? (-c) with
    | none => simp [h1, h2] at h
    | some ei =>
      simp only [h1, h2, Option.some.injEq] at h; subst h
      have hswap := step_imm (!isSub) (-c) ei h2
      have hopEq :
          (if !isSub then Operation.SUBS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei
           else Operation.ADDS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei) =
          (if isSub then Operation.ADDS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei
           else Operation.SUBS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei) := by
        cases isSub <;> rfl
      rw [hopEq] at hswap
      refine armWp_mono hswap ?_
      rintro s' ⟨hr, hdm, hz⟩
      cases isSub <;>
        simpa [Bool.false_eq_true, Bool.not_false, Bool.not_true,
          BitVec.sub_eq_add_neg, BitVec.sub_neg] using And.intro hr (And.intro hdm hz)

theorem armLogicImmFlagsDir_wp [Host] {n : Nat} (hn : n = 32 ∨ n = 64)
    (d rx : XReg) (c64 : BitVec 64) {dir : Instr}
    (hdir : armLogicImmFlagsDirI .and (armWidthOf n) d rx (Int64.ofBitVec c64) = some dir)
    (s : MachineData) :
    let res := ((s.regs.getXReg rx).toBitVec.setWidth n) &&& (c64.setWidth n)
    _root_.Program.wp [Kraken.Directive.instr dir] (fun s' =>
      s'.regs = (wr s d (res.setWidth 64)).regs ∧
      s'.dmem = s.dmem ∧
      s'.status.z = (res == 0#n)) (fun _ _ => False) s := by
  dsimp only [armLogicImmFlagsDirI] at hdir
  simp only [Option.some.injEq] at hdir; subst hdir
  refine armDirFallsTo_wp fun {_} p next jmp Q hkQ => by
    rcases hn with rfl | rfl <;>
      (simp only [armIselInsI, armWidthOf, t_step_simp, ConstExpr.interp!,
         int64_toInt_ofBitVec_setWidth, RegWidth.bits, MemWidth.bits,
         StatusFlags.from_result, BitVec.zero];
       exact hkQ _ ⟨rfl, rfl, rfl⟩)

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
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
      (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
      (fun _ _ => False) s := by
  have runNonFlag : armBinOpScrIns scr k n pa pb d = some (c, clob, scrOut) →
      _root_.Program.wp (emitClean c) (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
        (XRegOrSp.reg d ∉ armScratch →
          ScrOk armMach armScratch scrOut s' ∧
          (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
            s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
        (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
        (fun _ _ => False) s := fun hc' => by
    have hcl : clob = maskNone := armBinOpScrIns_clob_none scr k pa pb d hc'
    exact armWp_mono (armBinOpScr_wp_core k pa pb d hc' hga hgb hscr hpa hpb)
      fun _ ⟨hg, hm, hfr, hsc16⟩ => ⟨hg, hm, hfr, hsc16, fun hne => absurd hcl hne⟩
  have runFlag : (k = .add ∨ k = .sub ∨ k = .and) → (n = 32 ∨ n = 64) →
      armBinOpFlagsScrCore scr k n pa pb d = some (c, clob, scrOut) →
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
    intro hk' hn3264 hc
    dsimp only [armBinOpFlagsScrCore] at hc
    have hn64 : n ≤ 64 := by rcases hn3264 with rfl | rfl <;> decide
    have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
    have fbRun : (armArgInScr scr .X16 pa >>= fun a => armArgInScr a.2.2 .X17 pb >>= fun b =>
        some (a.1 ++ b.1 ++ [armBinDirFlagsI k (armWidthOf n) d a.2.1 b.2.1],
          maskNZCV, b.2.2)) = some (c, clob, scrOut) →
        _root_.Program.wp (emitClean c) (fun s' =>
          GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
          (XRegOrSp.reg d ∉ armScratch →
            ScrOk armMach armScratch scrOut s' ∧
            (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
              s'.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
          (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
          (fun _ _ => False) s := fun h => by
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨ca, ra, scr₁⟩, ha, ⟨cb, rb, scr₂⟩, hb, rfl, rfl, rfl⟩
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armArgs2Scr_wp hn64 hn64 ha hb hpa hpb hga hgb hscr) ?_
      rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂, hscr₂, hx16_2⟩
      refine armWp_mono
        (armWrFlagsScr_after_scratch_core hn64 d
          (target := armBinEval k va vb) ?_ hd₂ hfr₂ hscr₂) ?_
      · have hwp := armBinDirFlags_wp k hk' (armWidthOf n) d ra rb s₂
        rcases hn3264 with rfl | rfl
        · rw [show armWidthOf 32 = .W32 from rfl] at hwp
          simp only [RegWidth.bits, MemWidth.bits] at hra hrb hwp ⊢
          rw [hra, hrb] at hwp; exact hwp
        · rw [show armWidthOf 64 = .W64 from rfl] at hwp
          simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hra hrb hwp ⊢
          rw [hra, hrb] at hwp; exact hwp
      · rintro s' ⟨hg, hm, hfr, hsc16, hfc⟩
        refine ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, ?_⟩, hfc⟩
        rintro (hpaReg | ⟨hmul, _⟩)
        · exact (hsc16 hd).2.trans (hx16_2 hpaReg)
        · rcases hk' with h | h | h <;> cases (h.symm.trans hmul)
    have killNon : k = .mul ∨ k = .or ∨ k = .xor → False := fun h => by
      rcases hk' with rfl | rfl | rfl <;> rcases h with h | h | h <;> cases h
    cases pa with
    | vec v => exact v.elim
    | gpr r => cases r with
      | SP => cases pb with
        | vec v => exact v.elim
        | gpr _ | imm _ =>
          cases k with
          | mul => exact (killNon (Or.inl rfl)).elim
          | or => exact (killNon (Or.inr (Or.inl rfl))).elim
          | xor => exact (killNon (Or.inr (Or.inr rfl))).elim
          | add | sub | «and» => dsimp only at hc; exact fbRun hc
      | reg ra => cases pb with
        | vec v => exact v.elim
        | gpr r2 => cases r2 with
          | SP | reg _ =>
            cases k with
            | mul => exact (killNon (Or.inl rfl)).elim
            | or => exact (killNon (Or.inr (Or.inl rfl))).elim
            | xor => exact (killNon (Or.inr (Or.inr rfl))).elim
            | add | sub | «and» => dsimp only at hc; exact fbRun hc
        | imm imm =>
          have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
          have him : imm = vb := hpb
          cases k with
          | mul => exact (killNon (Or.inl rfl)).elim
          | or => exact (killNon (Or.inr (Or.inl rfl))).elim
          | xor => exact (killNon (Or.inr (Or.inr rfl))).elim
          | add =>
            dsimp only at hc
            cases hadd : armAddSubImmFlagsI? false (armWidthOf n) d ra imm with
            | some dir =>
              rw [hadd] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              refine armWp_mono (armWrFlagsScr_after_scratch_core hn64 d ?_ rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hsc16, hfc⟩ =>
                  ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩, hfc⟩
              simpa [armBinEval, hra, him] using armAddSubImmFlagsI_wp hn3264 false d ra imm hadd s
            | none =>
              rw [hadd] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨⟨cb', rb, scr'⟩, hb, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
              simp only [armArgInScr, Option.some.injEq, Prod.mk.injEq] at hb
              rcases hb with ⟨rfl, rfl, rfl⟩
              exact fbRun (by simp [armArgInScr])
          | sub =>
            dsimp only at hc
            cases hsub : armAddSubImmFlagsI? true (armWidthOf n) d ra imm with
            | some dir =>
              rw [hsub] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              refine armWp_mono (armWrFlagsScr_after_scratch_core hn64 d ?_ rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hsc16, hfc⟩ =>
                  ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩, hfc⟩
              simpa [armBinEval, hra, him] using armAddSubImmFlagsI_wp hn3264 true d ra imm hsub s
            | none =>
              rw [hsub] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨⟨cb', rb, scr'⟩, hb, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
              simp only [armArgInScr, Option.some.injEq, Prod.mk.injEq] at hb
              rcases hb with ⟨rfl, rfl, rfl⟩
              exact fbRun (by simp [armArgInScr])
          | «and» =>
            dsimp only at hc
            by_cases h0 : (imm == 0#n) = true
            · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
              have him0 : vb = 0#n := him ▸ beq_iff_eq.mp h0
              refine armWp_mono (armWrFlagsScr_after_scratch_core hn64 d
                (armDirFallsTo_wp fun {_} p next jmp Q hkQ => ?_) rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hsc16, hfc⟩ =>
                  ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩, hfc⟩
              rcases hn3264 with rfl | rfl
              · rw [show armWidthOf 32 = .W32 from rfl]
                simp only [armIselInsI, t_step_simp, Int64.toInt_zero, Int.toNat_zero,
                  BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits,
                  StatusFlags.from_result, BitVec.zero, BitVec.and_zero]
                rw [him0] at hkQ; dsimp only [armBinEval] at hkQ; rw [BitVec.and_zero] at hkQ
                exact hkQ _ ⟨rfl, rfl, rfl⟩
              · rw [show armWidthOf 64 = .W64 from rfl]
                simp only [armIselInsI, t_step_simp, Int64.toInt_zero, Int.toNat_zero,
                  BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq,
                  StatusFlags.from_result, BitVec.zero, BitVec.and_zero]
                rw [him0] at hkQ; dsimp only [armBinEval] at hkQ; rw [BitVec.and_zero] at hkQ
                exact hkQ _ ⟨rfl, rfl, rfl⟩
            · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hm1 : (imm == ~~~0#n) = true
              · simp only [hm1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨rfl, rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
                have hm1' : vb = ~~~0#n := him ▸ beq_iff_eq.mp hm1
                have handAll : va &&& ~~~0#n = va := by
                  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
                refine armWp_mono (armWrFlagsScr_after_scratch_core hn64 d
                  (armDirFallsTo_wp fun {_} p next jmp Q hkQ => ?_) rfl hfr0 hscr)
                  fun s' ⟨hg, hm, hfr, hsc16, hfc⟩ =>
                    ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩, hfc⟩
                rcases hn3264 with rfl | rfl
                · rw [show armWidthOf 32 = .W32 from rfl]
                  simp only [armIselInsI, t_step_simp, Int64.toInt_zero, Int.toNat_zero,
                    BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits,
                    StatusFlags.from_result, BitVec.zero, hra, BitVec.and_self]
                  rw [hm1'] at hkQ; dsimp only [armBinEval] at hkQ; rw [handAll] at hkQ
                  exact hkQ _ ⟨rfl, rfl, rfl⟩
                · rw [show armWidthOf 64 = .W64 from rfl]
                  rw [BitVec.setWidth_eq] at hra
                  simp only [armIselInsI, t_step_simp, Int64.toInt_zero, Int.toNat_zero,
                    BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq,
                    StatusFlags.from_result, BitVec.zero, hra, BitVec.and_self]
                  rw [hm1'] at hkQ; dsimp only [armBinEval] at hkQ; rw [handAll] at hkQ
                  exact hkQ _ ⟨rfl, rfl, rfl⟩
              · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hc
                by_cases hval : armIsValidLogicalImm (armWidthOf n) (imm.setWidth 64) = true
                · simp only [hval, ↓reduceIte] at hc
                  rcases Option.bind_eq_some_iff.mp hc with ⟨dir, hdir, hc'⟩
                  rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
                  rw [emitClean_cons, emitClean_nil]
                  refine armWp_mono (armWrFlagsScr_after_scratch_core hn64 d ?_ rfl hfr0 hscr)
                    fun s' ⟨hg, hm, hfr, hsc16, hfc⟩ =>
                      ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩, hfc⟩
                  have hc64 : (imm.setWidth 64).setWidth n = vb := by
                    rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, him]
                  simpa [armBinEval, hra, hc64] using
                    armLogicImmFlagsDir_wp hn3264 d ra (imm.setWidth 64) hdir s
                · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hc
                  rcases Option.bind_eq_some_iff.mp hc with ⟨⟨cb', rb, scr'⟩, hb, hc'⟩
                  rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
                  simp only [armArgInScr, Option.some.injEq, Prod.mk.injEq] at hb
                  rcases hb with ⟨rfl, rfl, rfl⟩
                  exact fbRun (by simp [armArgInScr])
    | imm imm => cases pb with
      | vec v => exact v.elim
      | imm _ =>
        cases k with
        | mul => exact (killNon (Or.inl rfl)).elim
        | or => exact (killNon (Or.inr (Or.inl rfl))).elim
        | xor => exact (killNon (Or.inr (Or.inr rfl))).elim
        | add | sub | «and» => dsimp only at hc; exact fbRun hc
      | gpr r => cases r with
        | SP =>
          cases k with
          | mul => exact (killNon (Or.inl rfl)).elim
          | or => exact (killNon (Or.inr (Or.inl rfl))).elim
          | xor => exact (killNon (Or.inr (Or.inr rfl))).elim
          | add | sub | «and» => dsimp only at hc; exact fbRun hc
        | reg rb =>
          have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
          have him : imm = va := hpa
          cases k with
          | mul => exact (killNon (Or.inl rfl)).elim
          | or => exact (killNon (Or.inr (Or.inl rfl))).elim
          | xor => exact (killNon (Or.inr (Or.inr rfl))).elim
          | add =>
            dsimp only at hc
            cases hadd : armAddSubImmFlagsI? false (armWidthOf n) d rb imm with
            | some dir =>
              rw [hadd] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              refine armWp_mono (armWrFlagsScr_after_scratch_core hn64 d ?_ rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hsc16, hfc⟩ =>
                  ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun h => by
                    rcases h with ⟨rx, hrx⟩ | ⟨hmul, _⟩
                    · cases hrx
                    · cases hmul⟩, hfc⟩
              simpa [armBinEval, hrb, him, BitVec.add_comm] using
                armAddSubImmFlagsI_wp hn3264 false d rb imm hadd s
            | none =>
              rw [hadd] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨⟨ca', ra, scr'⟩, ha, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
              simp only [armArgInScr, Option.some.injEq, Prod.mk.injEq] at ha
              rcases ha with ⟨rfl, rfl, rfl⟩
              exact fbRun (by simp [armArgInScr])
          | sub =>
            dsimp only at hc
            by_cases h0 : imm == 0#n
            · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
              have him0 : va = 0#n := him ▸ beq_iff_eq.mp h0
              refine armWp_mono (armWrFlagsScr_after_scratch_core hn64 d
                (armDirFallsTo_wp fun {_} p next jmp Q hkQ => ?_) rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hsc16, hfc⟩ =>
                  ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun h => by
                    rcases h with ⟨rx, hrx⟩ | ⟨hmul, _⟩
                    · cases hrx
                    · cases hmul⟩, hfc⟩
              rcases hn3264 with rfl | rfl
              · rw [show armWidthOf 32 = .W32 from rfl]
                simp only [armIselInsI, t_step_simp, Int64.toInt_zero, Int.toNat_zero,
                  BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits, StatusFlags.subs,
                  StatusFlags.from_result, BitVec.zero] at hrb ⊢
                rw [hrb]; rw [him0] at hkQ; exact hkQ _ ⟨rfl, rfl, rfl⟩
              · rw [show armWidthOf 64 = .W64 from rfl]
                simp only [armIselInsI, t_step_simp, Int64.toInt_zero, Int.toNat_zero,
                  BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq,
                  StatusFlags.subs, StatusFlags.from_result, BitVec.zero] at hrb ⊢
                rw [hrb]; rw [him0] at hkQ; exact hkQ _ ⟨rfl, rfl, rfl⟩
            · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hm1 : imm == ~~~0#n
              · simp only [hm1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨rfl, rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
                have hm1' : va = ~~~0#n := him ▸ beq_iff_eq.mp hm1
                have hnot : (~~~vb) = va - vb := by
                  rw [hm1']; symm; apply BitVec.eq_of_toNat_eq
                  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
                  have hlt := vb.isLt
                  simp [BitVec.toNat_not, BitVec.toNat_sub]
                  rw [show 2 ^ n - vb.toNat + (2 ^ n - 1) = (2 ^ n - 1 - vb.toNat) + 2 ^ n
                      by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                refine armWp_mono (armWrDstScr_wp_core hn64
                    (armOrnNotDir_wp (armWidthOf n) d rb s) rfl hfr0 hscr ?_ ?_)
                  fun s' ⟨hg, hm, hfr, hsc16⟩ =>
                    ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun h => by
                      rcases h with ⟨rx, hrx⟩ | ⟨hmul, _⟩
                      · cases hrx
                      · cases hmul⟩, fun hne => absurd rfl hne⟩
                · rcases hn3264 with rfl | rfl
                  · rw [show armWidthOf 32 = .W32 from rfl]
                    simp [RegWidth.bits, MemWidth.bits, hrb, armBinEval, hnot]
                  · rw [show armWidthOf 64 = .W64 from rfl]
                    simp only [BitVec.setWidth_eq] at hrb
                    simp [RegWidth.bits, MemWidth.bits, hrb, armBinEval, hnot]
                · intro hn32; subst hn32
                  rw [show armWidthOf 32 = .W32 from rfl]
                  simp [RegWidth.bits, MemWidth.bits, hrb, armBinEval, hnot]
              · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hc
                rcases Option.bind_eq_some_iff.mp hc with ⟨⟨ca', ra, scr'⟩, ha, hc'⟩
                rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
                simp only [armArgInScr, Option.some.injEq, Prod.mk.injEq] at ha
                rcases ha with ⟨rfl, rfl, rfl⟩
                exact fbRun (by simp [armArgInScr])
          | «and» =>
            dsimp only at hc
            by_cases h0 : (imm == 0#n) = true
            · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
              have him0 : va = 0#n := him ▸ beq_iff_eq.mp h0
              refine armWp_mono (armWrFlagsScr_after_scratch_core hn64 d
                (armDirFallsTo_wp fun {_} p next jmp Q hkQ => ?_) rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hsc16, hfc⟩ =>
                  ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun h => by
                    rcases h with ⟨rx, hrx⟩ | ⟨hmul, _⟩
                    · cases hrx
                    · cases hmul⟩, hfc⟩
              rcases hn3264 with rfl | rfl
              · rw [show armWidthOf 32 = .W32 from rfl]
                simp only [armIselInsI, t_step_simp, Int64.toInt_zero, Int.toNat_zero,
                  BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits,
                  StatusFlags.from_result, BitVec.zero, BitVec.zero_and]
                rw [him0] at hkQ; dsimp only [armBinEval] at hkQ; rw [BitVec.zero_and] at hkQ
                exact hkQ _ ⟨rfl, rfl, rfl⟩
              · rw [show armWidthOf 64 = .W64 from rfl]
                simp only [armIselInsI, t_step_simp, Int64.toInt_zero, Int.toNat_zero,
                  BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq,
                  StatusFlags.from_result, BitVec.zero, BitVec.zero_and]
                rw [him0] at hkQ; dsimp only [armBinEval] at hkQ; rw [BitVec.zero_and] at hkQ
                exact hkQ _ ⟨rfl, rfl, rfl⟩
            · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hm1 : (imm == ~~~0#n) = true
              · simp only [hm1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨rfl, rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
                have hm1' : va = ~~~0#n := him ▸ beq_iff_eq.mp hm1
                have handAll : ~~~0#n &&& vb = vb := by
                  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
                refine armWp_mono (armWrFlagsScr_after_scratch_core hn64 d
                  (armDirFallsTo_wp fun {_} p next jmp Q hkQ => ?_) rfl hfr0 hscr)
                  fun s' ⟨hg, hm, hfr, hsc16, hfc⟩ =>
                    ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun h => by
                      rcases h with ⟨rx, hrx⟩ | ⟨hmul, _⟩
                      · cases hrx
                      · cases hmul⟩, hfc⟩
                rcases hn3264 with rfl | rfl
                · rw [show armWidthOf 32 = .W32 from rfl]
                  simp only [armIselInsI, t_step_simp, Int64.toInt_zero, Int.toNat_zero,
                    BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits,
                    StatusFlags.from_result, BitVec.zero, hrb, BitVec.and_self]
                  rw [hm1'] at hkQ; dsimp only [armBinEval] at hkQ; rw [handAll] at hkQ
                  exact hkQ _ ⟨rfl, rfl, rfl⟩
                · rw [show armWidthOf 64 = .W64 from rfl]
                  rw [BitVec.setWidth_eq] at hrb
                  simp only [armIselInsI, t_step_simp, Int64.toInt_zero, Int.toNat_zero,
                    BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq,
                    StatusFlags.from_result, BitVec.zero, hrb, BitVec.and_self]
                  rw [hm1'] at hkQ; dsimp only [armBinEval] at hkQ; rw [handAll] at hkQ
                  exact hkQ _ ⟨rfl, rfl, rfl⟩
              · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hc
                by_cases hval : armIsValidLogicalImm (armWidthOf n) (imm.setWidth 64) = true
                · simp only [hval, ↓reduceIte] at hc
                  rcases Option.bind_eq_some_iff.mp hc with ⟨dir, hdir, hc'⟩
                  rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
                  rw [emitClean_cons, emitClean_nil]
                  refine armWp_mono (armWrFlagsScr_after_scratch_core hn64 d ?_ rfl hfr0 hscr)
                    fun s' ⟨hg, hm, hfr, hsc16, hfc⟩ =>
                      ⟨hg, hm, hfr, fun hd => ⟨(hsc16 hd).1, fun h => by
                        rcases h with ⟨rx, hrx⟩ | ⟨hmul, _⟩
                        · cases hrx
                        · cases hmul⟩, hfc⟩
                  have hc64 : (imm.setWidth 64).setWidth n = va := by
                    rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, him]
                  simpa [armBinEval, hrb, hc64, BitVec.and_comm] using
                    armLogicImmFlagsDir_wp hn3264 d rb (imm.setWidth 64) hdir s
                · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hc
                  rcases Option.bind_eq_some_iff.mp hc with ⟨⟨ca', ra, scr'⟩, ha, hc'⟩
                  rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
                  simp only [armArgInScr, Option.some.injEq, Prod.mk.injEq] at ha
                  rcases ha with ⟨rfl, rfl, rfl⟩
                  exact fbRun (by simp [armArgInScr])
  cases k with
  | or | xor | mul => dsimp only [armBinOpFlagsScrIns] at hc; exact runNonFlag hc
  | add | sub | «and» =>
    dsimp only [armBinOpFlagsScrIns] at hc
    cases hfl : (!(n == 32 || n == 64) || armUsePlainBin vh pa pb)
    · simp only [Bool.not_true, Bool.false_or, hfl, Bool.false_eq_true, ↓reduceIte] at hc
      have hn3264 : n = 32 ∨ n = 64 := by
        have h1 : (n == 32 || n == 64) = true := by
          cases h : (n == 32 || n == 64) <;> simp_all
        simpa [Bool.or_eq_true, beq_iff_eq] using h1
      exact runFlag
        (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
        hn3264 hc
    · simp only [Bool.not_true, Bool.false_or, hfl, ↓reduceIte] at hc
      exact runNonFlag hc



/-- Scratch-aware weakest-precondition specification for `armBinOpFlagsScrIns`, proving `GprHoldsZ`,
`Frame`, `ScrOk`, `.X16` preservation, and `FlagCmpOk ... true` when `clob ≠ FlagMask.none`. -/
theorem armBinOpFlagsScr_wp [Host] {scr : List (Reg × BitVec 64)} (k : ArmBinK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) (vh : VariantHint)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hc : armBinOpFlagsScrIns scr k n pa pb d vh = some (c, clob, scrOut))
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      ScrOk armMach armScratch scrOut s' ∧
      (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
        s'.regs.getXReg .X16 = s.regs.getXReg .X16) ∧
      (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
      (fun _ _ => False) s :=
  armWp_mono (armBinOpFlagsScr_wp_core k pa pb d vh hc hga hgb hscr hpa hpb)
    fun _ ⟨hg, hm, hfr, hsc16, hfc⟩ => ⟨hg, hm, hfr, (hsc16 hd).1, (hsc16 hd).2, hfc⟩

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
  rw [Option.map_eq_some_iff] at hc
  rcases hc with ⟨⟨c', clob', scrOut⟩, hc', hpair⟩
  cases hpair
  exact armWp_mono (armBinOpFlagsScr_wp_core k pa pb d vh hc' hga hgb (scrOk_nil s) hpa hpb)
    fun _ ⟨hg, hm, hfr, _, hfc⟩ => ⟨hg, hm, hfr, hfc⟩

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
  dsimp only [armGpr, armAluZeroOut?, armOp] at hfl hc0
  have hw : (w == 32 || w == 64) = true := by
    cases hw : (w == 32 || w == 64)
    · simp only [hw, Bool.not_false, ↓reduceIte] at hfl; cases hfl
    · rfl
  simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfl
  cases pd with
  | vec v => exact v.elim
  | gpr r => cases r with
    | SP => simp at hfl
    | reg d =>
      obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
      have mkBin (bk : ArmBinK) {pa pb : PArg Reg Empty ArmCond (.bits w)} {va vb : BitVec w}
          (hbi : armBinOpFlagsIns bk w pa pb d vh = some (ci, clob))
          (hpa : armMach.PArgHolds s (.bits w) pa va) (hpb : armMach.PArgHolds s (.bits w) pb vb)
          (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
          (hP : P (armBinEval bk va vb, ())) (heq : eqNe = true) :
          armMach.FallsTo armGpr.condReads h k (emitClean ci)
            ((@PDst.gpr Reg Empty ArmCond (.bits w) (.reg d)).gprs ++ armScratch) [] clob s
            (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧
                armMach.PDstHolds s' (.bits w) (.gpr (.reg d)) rv ∧
                (∀ rd, w = 32 → (@PDst.gpr Reg Empty ArmCond (.bits w) (.reg d)) = .gpr rd →
                  armGpr.zeroUpper32Op code pas (.gpr rd, ()) = true →
                  armMach.getGpr s' rd = rv.setWidth 64) ∧
                FlagCmpOk armMach armGpr s' rv 0#w eqNe) ∧
              armMach.mem s' = armMach.mem s) post := by
        subst heq
        refine armFallsTo_of_wp (armWp_mono (armBinOpFlags_wp bk pa pb d vh hbi hga hgb hpa hpb)
          fun s' ⟨hg, hm, hfr, hfc⟩ => ?_)
        · refine ⟨⟨⟨armBinEval bk va vb, hP, hg.1, fun rd hw32 hrd _ => ?_, hfc hcl⟩, hm⟩, hfr⟩
          cases hrd; exact hg.2 hw32
      cases code with
      | add _ =>
        rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
        have ⟨hpa, hpb⟩ := trel2_inv hvs
        have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
          hargs r (by rw [tupArgGprs_cons, List.mem_append]; exact Or.inl hr)
        have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
          hargs r (by
            rw [tupArgGprs_cons, List.mem_append, tupArgGprs_cons, List.mem_append]
            exact Or.inr (Or.inl hr))
        simp only [Option.some.injEq] at hfl
        exact mkBin .add hc hpa hpb hga hgb hwp hfl.symm
      | sub _ =>
        rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
        have ⟨hpa, hpb⟩ := trel2_inv hvs
        have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
          hargs r (by rw [tupArgGprs_cons, List.mem_append]; exact Or.inl hr)
        have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
          hargs r (by
            rw [tupArgGprs_cons, List.mem_append, tupArgGprs_cons, List.mem_append]
            exact Or.inr (Or.inl hr))
        simp only [Option.some.injEq] at hfl
        exact mkBin .sub hc hpa hpb hga hgb hwp hfl.symm
      | «and» _ =>
        rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
        have ⟨hpa, hpb⟩ := trel2_inv hvs
        have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
          hargs r (by rw [tupArgGprs_cons, List.mem_append]; exact Or.inl hr)
        have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
          hargs r (by
            rw [tupArgGprs_cons, List.mem_append, tupArgGprs_cons, List.mem_append]
            exact Or.inr (Or.inl hr))
        simp only [Option.some.injEq] at hfl
        exact mkBin .and hc hpa hpb hga hgb hwp hfl.symm
      | _ => cases hfl


theorem armOpScr_binFlags_spec {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
    (bk : ArmBinK) {code : OpCode [.bits n, .bits n] [.bits n]}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} (d : XReg) (vh : VariantHint)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {va vb : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : (armBinOpFlagsScrIns scr bk n pa pb d vh).map
      (fun (c, cl, s') => (emitClean c, cl, s')) = some (c, clob, scrOut))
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
  obtain ⟨⟨ci, cl', scr'⟩, hci, hceq⟩ := Option.map_eq_some_iff.mp hc
  rcases hceq with ⟨rfl, rfl, rfl⟩
  have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
    hargs r (by rw [tupArgGprs_cons, List.mem_append]; exact Or.inl hr)
  have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
    hargs r (by
      rw [tupArgGprs_cons, List.mem_append, tupArgGprs_cons, List.mem_append]
      exact Or.inr (Or.inl hr))
  by_cases hzAnd : code = .and (.bits n) ∧ (n = 8 ∨ n = 16) ∧
      armZeroExtOp code (pa, pb, ()) (.gpr (.reg d), ()) = true
  · rcases hzAnd with ⟨rfl, hn816, hz⟩
    obtain rfl := hbk.1 rfl
    have hci' : armBinOpScrIns scr .and n pa pb d = some (ci, clob, scrOut) := by
      dsimp only [armBinOpFlagsScrIns] at hci
      have hnot3264 : (!(n == 32 || n == 64)) = true := by rcases hn816 with rfl | rfl <;> rfl
      simpa [hnot3264] using hci
    refine armFallsTo_of_wp (armWp_mono
      (armBinOpScr_and816_abi_wp hn816 pa pb d hz hci' hd hscr hpa hpb)
      fun s' ⟨habi, hm, hfr, hs, hx16, hcl⟩ =>
        ⟨⟨⟨(va &&& vb, ()), hres, .cons habi.toGprHolds .nil, fun _ => habi⟩, hm, hs,
          fun hr => congrArg UInt64.toBitVec (hx16 (hr.elim id fun ⟨h, _⟩ => by cases h)),
          fun hne => absurd hcl hne⟩,
          by simpa [tupDstGprs] using hfr⟩)
  · refine armFallsTo_of_wp
      (armWp_mono (armBinOpFlagsScr_wp bk pa pb d vh hci hd hga hgb hscr hpa hpb)
        fun s' ⟨hg, hm, hfr, hs, hx16, hfc⟩ =>
          ⟨⟨⟨(armBinEval bk va vb, ()), hres, .cons hg.1 .nil, ?_⟩, hm, hs,
            fun hr => congrArg UInt64.toBitVec (hx16 hr), hfc⟩, ?_⟩)
    · intro hz
      have hn32 : n = 32 := by
        cases code with
        | «and» _ =>
          by_cases h32 : n = 32
          · exact h32
          · exfalso; apply hzAnd; refine ⟨rfl, ?_, hz⟩
            dsimp only [armZeroExtOp] at hz
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h32,
              Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
            exact hz.1
        | lshr _ => exact absurd rfl hbk.2
        | _ =>
          exact beq_iff_eq.mp hz
      subst hn32
      exact ⟨by decide, hg.2 rfl⟩
    · simpa [tupDstGprs] using hfr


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

private theorem armOpAddrScr_fallback {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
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
    (_hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P)
    (hfast : armOpAddrScrFast? scr sa code pas dsts vh = none)
    (hc : (armOp code pas dsts vh).map (fun (c, cl) =>
        let keep := armKeepScr code pas
        (c, cl, if keep then scr else [], if keep then sa else none)) =
      some (c, clob, scrOut, saOut)) :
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
  letI := h
  obtain ⟨⟨c', cl'⟩, hop, hq⟩ := Option.map_eq_some_iff.mp hc
  rcases hq with ⟨rfl, rfl, rfl, rfl⟩
  have hnotCmp : ∀ {co w} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]},
      code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl) → False := by
    intro co w h1 h2 he; subst h1; subst h2; subst he
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨dst, ⟨⟩⟩
    dsimp only [armOpAddrScrFast?] at hfast; cases hfast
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
        have htr : TRel (as := [t0]) (armMach.PDstHolds s') (.gpr rd, ()) (rv, ()) :=
          .cons hab.toGprHolds .nil
        refine ⟨⟨(rv, ()), hp, htr, fun {t0' ht' rd'} hrd' _ => ?_,
          fun {co w pa pb pd lf} {h1 h2 _he} =>
            absurd _he (hnotCmp (co := co) (w := w) (h1 := h1) (h2 := h2))⟩, hm, scrOk_nil s',
          trivial⟩
        obtain rfl : t0 = t0' := (List.cons.inj ht').1; cases hrd'; exact hab
    · exact (hopSpec hop).conseq fun s' ⟨⟨rvs, hp, htr, hfc⟩, hm⟩ _ =>
        ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz0 => absurd ⟨t0, ht, rd, hdr, hz0⟩ hz,
          fun {co w pa pb pd lf} {h1 h2 _he} hp' hd' hl' =>
            @hfc co w pa pb pd lf h1 h2 _he hp' hd' hl'⟩, hm, scrOk_nil s', trivial⟩

private theorem armOpAddrScr_bin {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
    {sa sa' : Option (ScrAddr Reg)} (bk : ArmBinK) {code : OpCode [.bits n, .bits n] [.bits n]}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} (d : XReg)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {saOut : Option (ScrAddr Reg)} {va vb : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : (armBinOpScrIns scr bk n pa pb d).map
      (fun (ci, cl, s') => (emitClean ci, cl, s', sa')) = some (c, clob, scrOut, saOut))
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
          (killScrAddr
            (tupDstGprs (ts := [.bits n])
              ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]))
            saOut) s')
      post := by
  obtain ⟨⟨ci, cl_i, s_i⟩, hbi, rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hc
  have hmap : (armBinOpScrIns scr bk n pa pb d).map
      (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
      some (emitClean ci, clob, scrOut) :=
    Option.map_eq_some_iff.mpr ⟨(ci, clob, scrOut), hbi, rfl⟩
  refine (armOpScr_bin_spec bk (code := code) d hmap hargs hd hscr hpa hpb hres hbk).conseq
    fun sx ⟨hres', hm, hs, hx16⟩ hfr => ⟨hres', hm, hs, ?_⟩
  rcases hso with ⟨rx, rpa, rfl⟩ | ⟨hbk, rx, rpb, rfl⟩ | rfl
  · exact scrAddrOk_kill_reg hd hsa (hx16 (.inl ⟨rx, rpa⟩)) fun r hr hnr =>
      hfr.1 r (by simp [tupDstGprs, hr, hnr])
  · exact scrAddrOk_kill_reg hd hsa (hx16 (.inr ⟨hbk, rx, rpb⟩)) fun r hr hnr =>
      hfr.1 r (by simp [tupDstGprs, hr, hnr])
  · rw [show killScrAddr
        (tupDstGprs (ts := [.bits n])
          ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]))
        none = none from rfl]
    trivial

private theorem armOpAddrScr_binFlags {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
    {sa sa' : Option (ScrAddr Reg)} (bk : ArmBinK) {code : OpCode [.bits n, .bits n] [.bits n]}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} (d : XReg) (vh : VariantHint)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {saOut : Option (ScrAddr Reg)} {va vb : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : (armBinOpFlagsScrIns scr bk n pa pb d vh).map
      (fun (ci, cl, s') => (emitClean ci, cl, s', sa')) = some (c, clob, scrOut, saOut))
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
          (killScrAddr
            (tupDstGprs (ts := [.bits n])
              ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]))
            saOut) s')
      post := by
  obtain ⟨⟨ci, cl_i, s_i⟩, hbi, rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hc
  have hmap : (armBinOpFlagsScrIns scr bk n pa pb d vh).map
      (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
      some (emitClean ci, clob, scrOut) :=
    Option.map_eq_some_iff.mpr ⟨(ci, clob, scrOut), hbi, rfl⟩
  refine (armOpScr_binFlags_spec bk (code := code) d vh hmap hargs hd hscr hpa hpb hres hbk).conseq
    fun sx ⟨hres', hm, hs, hx16, _⟩ hfr => ⟨hres', hm, hs, ?_⟩
  rcases hso with ⟨rx, rpa, rfl⟩ | ⟨hbk, rx, rpb, rfl⟩ | rfl
  · exact scrAddrOk_kill_reg hd hsa (hx16 (.inl ⟨rx, rpa⟩)) fun r hr hnr =>
      hfr.1 r (by simp [tupDstGprs, hr, hnr])
  · exact scrAddrOk_kill_reg hd hsa (hx16 (.inr ⟨hbk, rx, rpb⟩)) fun r hr hnr =>
      hfr.1 r (by simp [tupDstGprs, hr, hnr])
  · rw [show killScrAddr
        (tupDstGprs (ts := [.bits n])
          ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]))
        none = none from rfl]
    trivial

private theorem armAddrScr_pa_ok {n : Nat} (bk : ArmBinK)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (sa : Option (ScrAddr Reg)) :
    (∃ rx, pa = .gpr (.reg rx) ∧
      (match pa with | .gpr (.reg _) => sa | _ => none) = sa) ∨
    (bk = .mul ∧ ∃ rx, pb = .gpr (.reg rx) ∧
      (match pa with | .gpr (.reg _) => sa | _ => none) = sa) ∨
    (match pa with | .gpr (.reg _) => sa | _ => none) = none := by
  cases pa with
  | gpr r => cases r with | reg rx => exact .inl ⟨rx, rfl, rfl⟩ | SP => exact .inr (.inr rfl)
  | _ => exact .inr (.inr rfl)

private theorem armOpAddrScr_fast_spec {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hfast : armOpAddrScrFast? scr sa code pas dsts vh = some (some (c, clob, scrOut, saOut)))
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
  letI := h
  cases code with
  | add t =>
    cases t; · cases hfast
    · rename_i n
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
      · have hd := hdsts (.reg d) (by simp [tupDstGprs])
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        dsimp only [armOpAddrScrFast?] at hfast; simp only [Option.some.injEq] at hfast
        exact (armOpAddrScr_binFlags .add (code := .add (.bits n)) d vh hfast hargs hd hscr hsa hpa
          hpb hwp (armAddrScr_pa_ok .add pa pb sa)
          ⟨(fun h => by cases h), (fun h => by cases h)⟩).conseq
            fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩ _ =>
              ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
              rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
              have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
              fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
      · cases hfast
      · exact vr.elim
    · cases hfast
    · cases hfast
  | sub t =>
    cases t; · cases hfast
    · rename_i n
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
      · have hd := hdsts (.reg d) (by simp [tupDstGprs])
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        dsimp only [armOpAddrScrFast?] at hfast; simp only [Option.some.injEq] at hfast
        exact (armOpAddrScr_binFlags .sub (code := .sub (.bits n)) d vh hfast hargs hd hscr hsa hpa
          hpb hwp (armAddrScr_pa_ok .sub pa pb sa)
          ⟨(fun h => by cases h), (fun h => by cases h)⟩).conseq
            fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩ _ =>
              ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
              rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
              have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
              fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
      · cases hfast
      · exact vr.elim
    · cases hfast
    · cases hfast
  | «and» t =>
    cases t; · cases hfast
    · rename_i n
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
      · have hd := hdsts (.reg d) (by simp [tupDstGprs])
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        dsimp only [armOpAddrScrFast?] at hfast; simp only [Option.some.injEq] at hfast
        exact (armOpAddrScr_binFlags .and (code := .and (.bits n)) d vh hfast hargs hd hscr hsa hpa
          hpb hwp (armAddrScr_pa_ok .and pa pb sa)
          ⟨(fun _ => rfl), (fun h => by cases h)⟩).conseq
            fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩ _ =>
              ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
              rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
              have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
              fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
      · cases hfast
      · exact vr.elim
    · cases hfast
    · cases hfast
  | mul t =>
    cases t; · cases hfast
    · rename_i n
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
      · have hd := hdsts (.reg d) (by simp [tupDstGprs])
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        dsimp only [armOpAddrScrFast?] at hfast; simp only [Option.some.injEq] at hfast
        exact (armOpAddrScr_bin .mul (code := .mul (.bits n)) d hfast hargs hd hscr hsa hpa hpb hwp
          (by cases pa with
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
              | _ => exact .inr (.inr rfl))
          ⟨(fun h => by cases h), (fun h => by cases h)⟩).conseq
            fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩ _ =>
            ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
              rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
              have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
              fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
      · cases hfast
      · exact vr.elim
    · cases hfast
    · cases hfast
  | «or» t =>
    cases t; · cases hfast
    · rename_i n
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
      · have hd := hdsts (.reg d) (by simp [tupDstGprs])
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        dsimp only [armOpAddrScrFast?] at hfast; simp only [Option.some.injEq] at hfast
        exact (armOpAddrScr_bin .or (code := .or (.bits n)) d hfast hargs hd hscr hsa hpa hpb hwp
          (armAddrScr_pa_ok .or pa pb sa)
          ⟨(fun h => by cases h), (fun h => by cases h)⟩).conseq
            fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩ _ =>
            ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
              rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
              have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
              fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
      · cases hfast
      · exact vr.elim
    · cases hfast
    · cases hfast
  | xor t =>
    cases t; · cases hfast
    · rename_i n
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
      · have hd := hdsts (.reg d) (by simp [tupDstGprs])
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        dsimp only [armOpAddrScrFast?] at hfast; simp only [Option.some.injEq] at hfast
        exact (armOpAddrScr_bin .xor (code := .xor (.bits n)) d hfast hargs hd hscr hsa hpa hpb hwp
          (armAddrScr_pa_ok .xor pa pb sa)
          ⟨(fun h => by cases h), (fun h => by cases h)⟩).conseq
            fun _ ⟨⟨rvs, hp, htr, hz⟩, hm, hs, hsa'⟩ _ =>
            ⟨⟨rvs, hp, htr, fun {t0 ht rd} hdr hz' => by
              rcases rvs with ⟨rv0, ⟨⟩⟩; cases ht; cases hdr; rcases htr with _ | ⟨hgh, _⟩
              have hza := hz hz'; rw [← hgh.2, hza.toGprHolds.2]; exact hza,
              fun {_ _ _ _ _ _ _ h2} => by cases h2⟩, hm, hs, hsa'⟩
      · cases hfast
      · exact vr.elim
    · cases hfast
    · cases hfast
  | cmp o t m hm =>
    subst hm
    cases t; · cases hfast
    · rename_i n
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩; rcases dsts with ⟨dst, ⟨⟩⟩
      dsimp only [armOpAddrScrFast?] at hfast; simp only [Option.some.injEq] at hfast
      obtain ⟨⟨ci, cl', s'⟩, hci, rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hfast
      have hmap : (armCmpOpScrIns scr o n pa pb dst).map
          (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
          some (emitClean ci, cl', s') :=
        Option.map_eq_some_iff.mpr ⟨(ci, cl', s'), hci, rfl⟩
      refine (armOpScr_cmp_spec o dst hmap hargs hdsts hscr (trel2_inv hrel).1 (trel2_inv hrel).2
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
      · have hkF : armCmpKeepSa o n pa pb dst = false := Bool.eq_false_iff.mpr hkeep
        simp only [hkF, Bool.false_eq_true, ↓reduceIte]
        rw [show killScrAddr (tupDstGprs (ts := [.bool]) (dst, ())) none = none from rfl]
        trivial
    · cases hfast
    · cases hfast
  | select t =>
    cases t; · cases hfast
    · rename_i n
      rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases vs with ⟨vc, va, vb, ⟨⟩⟩
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
      · have hd := hdsts (.reg d) (by simp [tupDstGprs])
        have ⟨hpc, hpa, hpb⟩ := trel3_inv hrel
        dsimp only [armOpAddrScrFast?] at hfast; simp only [Option.some.injEq] at hfast
        obtain ⟨⟨ci, cl', s'⟩, hsi, rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hfast
        have hmap : (armSelectOpScrIns scr n pc pa pb d).map
            (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
            some (emitClean ci, cl', s') :=
          Option.map_eq_some_iff.mpr ⟨(ci, cl', s'), hsi, rfl⟩
        refine (armOpScr_sel_spec d hmap hargs hd hscr hpc hpa hpb hwp).conseq
          fun sx ⟨hp, htr, hz, hm, hs, hx16⟩ hfr => ?_
        refine ⟨⟨((if vc then va else vb, ()) : Tup Val [.bits n]), hp, htr,
          fun {t0 ht rd} hdr hz' => by cases ht; cases hdr; exact hz hz',
          fun {_ _ _ _ _ _} _ {h2} => by cases h2⟩, hm, hs, ?_⟩
        cases pa with
        | gpr r => cases r with
          | reg rx =>
            exact scrAddrOk_kill_reg hd hsa (hx16 ⟨rx, rfl⟩) fun r hr hnr =>
              hfr.1 r (by simp [tupDstGprs, hr, hnr])
          | SP =>
            rw [show killScrAddr
              (tupDstGprs (ts := [.bits n])
                ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n])) none = none
              from rfl]
            trivial
        | _ =>
          rw [show killScrAddr
            (tupDstGprs (ts := [.bits n])
              ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n])) none = none
            from rfl]
          trivial
      · cases hfast
      · exact vr.elim
    · cases hfast
    · cases hfast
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
    rw [hfast] at hc
    exact armOpAddrScr_fallback hopSpec (fun {t0} {ht} {rd c' cl'} => @hopZext t0 ht rd c' cl')
      hargs hdsts hscr hsa hrel hwp hfast hc
  | some res =>
    rw [hfast] at hc; subst hc
    exact armOpAddrScr_fast_spec hfast hargs hdsts hscr hsa hrel hwp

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

private theorem armOpAddrScr_fast_noLab {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    (hfast : armOpAddrScrFast? scr sa code pas dsts vh = some (some (c, clob, scrOut, saOut)))
    (l : Sym) : Kraken.Directive.label l ∉ c := by
  have hmap {x : Option (List Instr × FlagMask × List (Reg × BitVec 64))}
      {sa' : Option (ScrAddr Reg)}
      (h : some (x.map (fun (c, cl, s') => (emitClean c, cl, s', sa'))) =
        some (some (c, clob, scrOut, saOut))) : Kraken.Directive.label l ∉ c := by
    simp only [Option.some.injEq] at h
    obtain ⟨⟨ci, cl, sc⟩, _, rfl, _, _, _⟩ := Option.map_eq_some_iff.mp h
    exact emitClean_noLab ci l
  cases code with
  | add t | sub t | mul t | «and» t | «or» t | xor t =>
    cases t <;> try cases hfast
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
    · exact hmap hfast
    · cases hfast
    · exact vr.elim
  | cmp o t m hm =>
    subst hm; cases t <;> try cases hfast
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨dst, ⟨⟩⟩; exact hmap hfast
  | select t =>
    cases t <;> try cases hfast
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩
    · exact hmap hfast
    · cases hfast
    · exact vr.elim
  | _ => cases hfast

theorem armOpAddrScr_noLab {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    (hc : armOpAddrScr scr sa code pas dsts vh = some (c, clob, scrOut, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  dsimp only [armOpAddrScr] at hc
  cases hfast : armOpAddrScrFast? scr sa code pas dsts vh with
  | none =>
    rw [hfast] at hc
    obtain ⟨⟨ci, cl⟩, hop, rfl, _, _, _⟩ := Option.map_eq_some_iff.mp hc
    exact emitCleanPair_noLab hop l
  | some res =>
    rw [hfast] at hc; subst hc
    exact armOpAddrScr_fast_noLab hfast l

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
  dsimp only [armGpr, armAluZeroOut?] at hfl hc0
  have hw : (w == 32 || w == 64) = true := by
    cases hw : (w == 32 || w == 64)
    · simp only [hw, Bool.not_false, ↓reduceIte] at hfl; cases hfl
    · rfl
  simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfl
  cases pd with
  | vec v => exact v.elim
  | gpr r => cases r with
    | SP => simp at hfl
    | reg d =>
      have hd : XRegOrSp.reg d ∉ armScratch := _hdst (.reg d) (by simp)
      have mkBin (bk : ArmBinK) {code' : OpCode [.bits w, .bits w] [.bits w]}
          {pa pb : PArg Reg Empty ArmCond (.bits w)} {va vb : BitVec w} {sa' : Option (ScrAddr Reg)}
          (hbi : (armBinOpFlagsScrIns scr bk w pa pb d vh).map
            (fun (ci, cl, s') => (emitClean ci, cl, s', sa')) = some (c, clob, scrOut, saOut))
          (hpa : armMach.PArgHolds s (.bits w) pa va)
          (hpb : armMach.PArgHolds s (.bits w) pb vb)
          (hga : ∀ r ∈ tupArgGprs (ts := [.bits w, .bits w]) (pa, pb, ()), r ∉ armScratch)
          (hP : P (armBinEval bk va vb, ())) (heq : eqNe = true)
          (hso : (∃ rx, pa = .gpr (.reg rx) ∧ sa' = sa) ∨
            (bk = .mul ∧ ∃ rx, pb = .gpr (.reg rx) ∧ sa' = sa) ∨ sa' = none)
          (hzu32 : w = 32 → armZeroExtOp code' (pa, pb, ()) (.gpr (.reg d), ()) = true)
          (hbk : (code' = .and (.bits w) → bk = .and) ∧ code' ≠ .lshr (.bits w)) :
          armMach.FallsTo armGpr.condReads h k c
              ((@PDst.gpr Reg Empty ArmCond (.bits w) (.reg d)).gprs ++ armScratch) [] clob s
            (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧
                armMach.PDstHolds s' (.bits w) (.gpr (.reg d)) rv ∧
                (∀ rd, w = 32 → (@PDst.gpr Reg Empty ArmCond (.bits w) (.reg d)) = .gpr rd →
                  armGpr.zeroUpper32Op code' (pa, pb, ()) (.gpr rd, ()) = true →
                  armMach.getGpr s' rd = rv.setWidth 64) ∧
                FlagCmpOk armMach armGpr s' rv 0#w eqNe) ∧
              armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
              ScrAddrOk armMach armScratch (some (.reg .X16))
                (killScrAddr ((@PDst.gpr Reg Empty ArmCond (.bits w) (.reg d)).gprs) saOut) s')
            post := by
        subst heq
        obtain ⟨⟨ci, cl_i, s_i⟩, hci, rfl, rfl, rfl, rfl⟩ := Option.map_eq_some_iff.mp hbi
        have hmap : (armBinOpFlagsScrIns scr bk w pa pb d vh).map
            (fun x => ((emitClean x.1 : List Directive), x.2.1, x.2.2)) =
            some (emitClean ci, clob, scrOut) :=
          Option.map_eq_some_iff.mpr ⟨(ci, clob, scrOut), hci, rfl⟩
        refine (armOpScr_binFlags_spec bk (code := code') d vh hmap hga hd hscr hpa hpb
          (P := fun rvs => rvs = (armBinEval bk va vb, ())) rfl hbk).conseq
          fun s' ⟨⟨rvs, hPr, htr, hzb⟩, hm, hsc, hx16, hfc⟩ hfr => ?_
        cases hPr; rcases htr with _ | ⟨hgh, _⟩
        refine ⟨⟨armBinEval bk va vb, hP, hgh, fun rd hw32 hrd _ => ?_, ?_⟩, hm, hsc, ?_⟩
        · cases hrd; have hza := hzb (hzu32 hw32); exact hza.2
        · exact hfc hcl
        · rcases hso with ⟨rx, rpa, rfl⟩ | ⟨hbk, rx, rpb, rfl⟩ | rfl
          · exact scrAddrOk_kill_reg hd hsa (hx16 (.inl ⟨rx, rpa⟩)) fun r hr hnr =>
              hfr.1 r (by simp [tupDstGprs, hr, hnr])
          · exact scrAddrOk_kill_reg hd hsa (hx16 (.inr ⟨hbk, rx, rpb⟩)) fun r hr hnr =>
              hfr.1 r (by simp [tupDstGprs, hr, hnr])
          · rw [show killScrAddr
                ((@PDst.gpr Reg Empty ArmCond (.bits w) (.reg d)).gprs) none = none from rfl]
            trivial
      cases code with
      | add _ =>
        rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
        have ⟨hpa, hpb⟩ := trel2_inv hvs
        simp only [Option.some.injEq] at hfl
        dsimp only [armOpAddrScr, armOpAddrScrFast?] at hc0
        exact mkBin .add (code' := .add (.bits w)) hc0 hpa hpb hargs hwp hfl.symm
          (armAddrScr_pa_ok .add pa pb sa) (fun hw32 => by subst hw32; rfl)
          ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | sub _ =>
        rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
        have ⟨hpa, hpb⟩ := trel2_inv hvs
        simp only [Option.some.injEq] at hfl
        dsimp only [armOpAddrScr, armOpAddrScrFast?] at hc0
        exact mkBin .sub (code' := .sub (.bits w)) hc0 hpa hpb hargs hwp hfl.symm
          (armAddrScr_pa_ok .sub pa pb sa) (fun hw32 => by subst hw32; rfl)
          ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | «and» _ =>
        rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
        have ⟨hpa, hpb⟩ := trel2_inv hvs
        simp only [Option.some.injEq] at hfl
        dsimp only [armOpAddrScr, armOpAddrScrFast?] at hc0
        exact mkBin .and (code' := .and (.bits w)) hc0 hpa hpb hargs hwp hfl.symm
          (armAddrScr_pa_ok .and pa pb sa) (fun hw32 => by subst hw32; rfl)
          ⟨(fun _ => rfl), (fun h => by cases h)⟩
      | _ => cases hfl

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
  letI := h
  rcases hm with rfl | rfl <;> (
    cases rd with
    | SP =>
      dsimp only [armGpr, armOp, emitCleanPair, armOpIns] at hop
      cases hop
    | reg d => cases rx with
      | SP =>
        dsimp only [armGpr, armOp, emitCleanPair, armOpIns] at hop
        rw [show armBinOpFlagsIns .sub _ (.gpr .SP) (.imm c) d vh =
            armBinOpIns .sub _ (.gpr .SP) (.imm c) d from rfl] at hop
        dsimp only [armBinOpIns, armBinOpScrIns, armArgInScr] at hop
        cases hop
      | reg x =>
        have hei := armSubImm12_eq c hclt
        dsimp only [armGpr, armOp, emitCleanPair, armOpIns] at hop
        rw [show armBinOpFlagsIns .sub _ (.gpr (.reg x)) (.imm c) d vh =
            armBinOpIns .sub _ (.gpr (.reg x)) (.imm c) d from rfl] at hop
        dsimp only [armBinOpIns, armBinOpScrIns] at hop
        simp only [armAddSubImmI?, hei] at hop
        rcases hop with ⟨rfl, rfl⟩
        exact armFallsTo_of_wp (armWp_mono (armSubImm32_wp (by decide) d x c hclt hrd s hei)
          fun _ ⟨hg, hm, hfr, _⟩ => ⟨⟨hg, hm⟩, hfr⟩))

theorem armOpScr_sub_zext32 (_ : armGpr.widenZextCmp = true) {fn} {h : Host} {k : Nat}
    {scr : List (Reg × BitVec 64)} {m : Nat} {rx : Reg} {c : BitVec m} {rd : Reg}
    {vh : VariantHint} {code : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {vx : BitVec m} {s : MachineData} {post : MachineState → Prop}
    (hf : armGpr.opScr? = some fn) (hm : m = 8 ∨ m = 16) (hclt : c.toNat < 4096)
    (_hrx : rx ∉ armScratch) (hrd : rd ∉ armScratch)
    (hop : fn scr (.sub (.bits m)) (.gpr rx, .imm c, ()) (.gpr rd, ()) vh =
      some (code, clob, scrOut))
    (hscr : ScrOk armMach armScratch scr s) (_hvx : GprHolds (armMach.getGpr s rx) (.bits m) vx) :
    armMach.FallsTo armGpr.condReads h k code (rd :: armScratch) [] clob s
      (fun s' =>
        (armMach.getGpr s' rd).setWidth 32 = (armMach.getGpr s rx).setWidth 32 - c.setWidth 32 ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s') post := by
  letI := h; cases hf
  rcases hm with rfl | rfl <;> (
    cases rd with
    | SP =>
      dsimp only [armGpr, armOpScr, armOpAddrScr, armOpAddrScrFast?, armOp,
        emitCleanPair, armOpIns] at hop
      cases hop
    | reg d => cases rx with
      | SP =>
        dsimp only [armGpr, armOpScr, armOpAddrScr, armOpAddrScrFast?, armBinOpFlagsScrIns,
          armBinOpScrIns, armArgInScr] at hop
        cases hop
      | reg x =>
        have hei := armSubImm12_eq c hclt
        dsimp only [armGpr, armOpScr, armOpAddrScr, armOpAddrScrFast?, armBinOpFlagsScrIns,
          armBinOpScrIns] at hop
        simp only [armAddSubImmI?, hei] at hop
        rcases hop with ⟨rfl, rfl, rfl⟩
        exact armFallsTo_of_wp (armWp_mono (armSubImm32_wp (by decide) d x c hclt hrd s hei)
          fun s' ⟨hg, hm, hfr, hsk⟩ => ⟨⟨hg, hm, scrOk_of_keeps hscr hsk⟩, hfr⟩))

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
  letI := h; cases hf
  rcases hm with rfl | rfl <;> (
    cases rd with
    | SP =>
      dsimp only [armGpr, armOpAddrScr, armOpAddrScrFast?, armOp, emitCleanPair, armOpIns] at hop
      cases hop
    | reg d => cases rx with
      | SP =>
        dsimp only [armGpr, armOpAddrScr, armOpAddrScrFast?, armBinOpFlagsScrIns,
          armBinOpScrIns, armArgInScr] at hop
        cases hop
      | reg x =>
        have hei := armSubImm12_eq c hclt
        dsimp only [armGpr, armOpAddrScr, armOpAddrScrFast?, armBinOpFlagsScrIns,
          armBinOpScrIns] at hop
        simp only [armAddSubImmI?, hei] at hop
        rcases hop with ⟨rfl, rfl, rfl, rfl⟩
        refine armFallsTo_of_wp (armWp_mono (armSubImm32_wp (by decide) d x c hclt hrd s hei)
          fun s' ⟨hg, hm, hfr, hsk⟩ => ?_)
        have hscr' := scrOk_of_keeps hscr hsk
        have hsa' := scrAddrOk_kill_reg hrd hsa (hsk (.reg .X16) x16_mem_scratch)
          fun r hr hnr => hfr.1 r (by simp [hr, hnr])
        exact ⟨⟨hg, hm, hscr', hsa'⟩, hfr⟩)

/-! ## `NonPair` Bounds for `armJnzGprInv` -/

theorem armJnzGprInv_nonpair (r : Reg) (inv : Bool) (l : Sym) :
    NonPair (armJnzGprInv r inv l).1 := by
  dsimp only [armJnzGprInv]
  cases r with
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
