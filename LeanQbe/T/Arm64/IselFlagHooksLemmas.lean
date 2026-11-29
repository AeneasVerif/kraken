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
  have hl' : Labels.label l = Host.addrOf j := hl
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

private theorem armBinOpIns_clob_none (k : ArmBinK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg) {c : List Instr} {clob : FlagMask}
    (hc : armBinOpIns k n pa pb d = some (c, clob)) : clob = maskNone := by
  dsimp only [armBinOpIns] at hc
  split at hc; · cases hc
  split at hc <;>
    (simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc;
     repeat (first
       | rfl
       | (split at hc <;> try (cases hc; rfl))
       | (rcases hc with ⟨_, _, hc⟩)
       | (rcases hc with ⟨rfl, rfl⟩)
       | (cases hc; rfl)))
  all_goals try rfl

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
      (simp only [armBinDirFlagsI, armIselInsI, t_step_simp, Int64.toInt_zero, Int.toNat_zero,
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
  simp only [armLogicImmFlagsDirI, Option.some.injEq] at hdir; subst hdir
  refine armDirFallsTo_wp fun {_} p next jmp Q hkQ => by
    rcases hn with rfl | rfl <;>
      (simp only [armIselInsI, armWidthOf, t_step_simp, ConstExpr.interp,
         int64_toInt_ofBitVec_setWidth, RegWidth.bits, MemWidth.bits,
         StatusFlags.from_result, BitVec.zero];
       exact hkQ _ ⟨rfl, rfl, rfl⟩)

private theorem armWrFlags_after_scratch [Host] {c : List Directive} {n : Nat} (hn64 : n ≤ 64)
    (d : XReg) {s s₂ : MachineData} {target : BitVec n}
    (hwp : _root_.Program.wp c (fun s' =>
      s'.regs = (wr s₂ d (target.setWidth 64)).regs ∧
      s'.dmem = s₂.dmem ∧
      s'.status.z = (target == 0#n)) (fun _ _ => False) s₂)
    (hd₂ : s₂.dmem = s.dmem)
    (hfr₂ : armMach.Frame armCondReads s s₂ armScratch [] maskNone) :
    _root_.Program.wp c (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n target ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNZCV ∧
      (maskNZCV ≠ FlagMask.none → FlagCmpOk armMach armGpr s' target 0#n true))
      (fun _ _ => False) s₂ :=
  armWp_mono hwp fun s' ⟨hregs, hdmem, hz⟩ => by
    have hget : ∀ r, get s' r = get (wr s₂ d (target.setWidth 64)) r := by
      intro r; cases r <;> simp [get, Reg64s.getRegOrSp64, hregs]
    have hfr' : armMach.Frame armCondReads s₂ s' (.reg d :: armScratch) [] maskNZCV :=
      armFrame_nzcv fun r hr => by
        rw [hget r]; exact get_wr_of_ne s₂ d _ r fun e => hr (e ▸ List.mem_cons_self)
    refine ⟨⟨⟨hn64, ?_⟩, fun hn32 => ?_⟩, hdmem.trans hd₂,
      armFrame_nzcv fun r hr => by
        have h2 := hfr₂.1 r fun hm => hr (List.mem_cons_of_mem _ hm)
        dsimp only [armMach] at h2 ⊢
        rw [hget r, get_wr_of_ne s₂ d _ r fun e => hr (by subst e; exact List.mem_cons_self)]
        exact h2,
      fun _ => flagCmpOk_eqNe_of_status_z hz⟩
    · dsimp only [armMach]
      rw [hget, get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]
    · subst hn32; dsimp only [armMach]; rw [hget, get_wr_same]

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
  have runNonFlag : armBinOpIns k n pa pb d = some (c, clob) →
      _root_.Program.wp (emitClean c) (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
        (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
        (fun _ _ => False) s := fun hc' => by
    have hcl : clob = maskNone := armBinOpIns_clob_none k pa pb d hc'
    exact armWp_mono (armBinOp_wp k pa pb d hc' hga hgb hpa hpb) fun _ ⟨hg, hm, hfr⟩ =>
      ⟨hg, hm, hfr, fun hne => absurd hcl hne⟩
  have runFlag : (k = .add ∨ k = .sub ∨ k = .and) → (n = 32 ∨ n = 64) →
      armBinOpFlagsCore k n pa pb d = some (c, clob) →
      _root_.Program.wp (emitClean c) (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
        (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
        (fun _ _ => False) s := by
    intro hk' hn3264 hc
    dsimp only [armBinOpFlagsCore] at hc
    have hn64 : n ≤ 64 := by rcases hn3264 with rfl | rfl <;> decide
    have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
    have fbRun : (armArgInIns .X16 pa >>= fun a => armArgInIns .X17 pb >>= fun b =>
        some (a.1 ++ b.1 ++ [armBinDirFlagsI k (armWidthOf n) d a.2 b.2], maskNZCV)) =
        some (c, clob) →
        _root_.Program.wp (emitClean c) (fun s' =>
          GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
          (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
          (fun _ _ => False) s := fun h => by
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, rfl, rfl⟩
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
      rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
      refine armWrFlags_after_scratch hn64 d ?_ hd₂ hfr₂
      have hwp := armBinDirFlags_wp k hk' (armWidthOf n) d ra rb s₂
      rcases hn3264 with rfl | rfl
      · rw [show armWidthOf 32 = .W32 from rfl] at hwp
        simp only [RegWidth.bits, MemWidth.bits] at hra hrb hwp ⊢
        rw [hra, hrb] at hwp; exact hwp
      · rw [show armWidthOf 64 = .W64 from rfl] at hwp
        simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hra hrb hwp ⊢
        rw [hra, hrb] at hwp; exact hwp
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
              rw [hadd] at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              refine armWrFlags_after_scratch hn64 d ?_ rfl hfr0
              simpa [armBinEval, hra, him] using armAddSubImmFlagsI_wp hn3264 false d ra imm hadd s
            | none =>
              rw [hadd] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨⟨cb', rb⟩, hb, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl⟩
              simp only [armArgInIns, Option.some.injEq, Prod.mk.injEq] at hb
              rcases hb with ⟨rfl, rfl⟩; exact fbRun (by simp [armArgInIns])
          | sub =>
            dsimp only at hc
            cases hsub : armAddSubImmFlagsI? true (armWidthOf n) d ra imm with
            | some dir =>
              rw [hsub] at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              refine armWrFlags_after_scratch hn64 d ?_ rfl hfr0
              simpa [armBinEval, hra, him] using armAddSubImmFlagsI_wp hn3264 true d ra imm hsub s
            | none =>
              rw [hsub] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨⟨cb', rb⟩, hb, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl⟩
              simp only [armArgInIns, Option.some.injEq, Prod.mk.injEq] at hb
              rcases hb with ⟨rfl, rfl⟩; exact fbRun (by simp [armArgInIns])
          | «and» =>
            dsimp only at hc
            by_cases hval : armIsValidLogicalImm (armWidthOf n) (imm.setWidth 64) = true
            · simp only [hval, ↓reduceIte] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨dir, hdir, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              refine armWrFlags_after_scratch hn64 d ?_ rfl hfr0
              have hc64 : (imm.setWidth 64).setWidth n = vb := by
                rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, him]
              simpa [armBinEval, hra, hc64] using
                armLogicImmFlagsDir_wp hn3264 d ra (imm.setWidth 64) hdir s
            · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨⟨cb', rb⟩, hb, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl⟩
              simp only [armArgInIns, Option.some.injEq, Prod.mk.injEq] at hb
              rcases hb with ⟨rfl, rfl⟩; exact fbRun (by simp [armArgInIns])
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
              rw [hadd] at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              refine armWrFlags_after_scratch hn64 d ?_ rfl hfr0
              simpa [armBinEval, hrb, him, BitVec.add_comm] using
                armAddSubImmFlagsI_wp hn3264 false d rb imm hadd s
            | none =>
              rw [hadd] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨⟨ca', ra⟩, ha, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl⟩
              simp only [armArgInIns, Option.some.injEq, Prod.mk.injEq] at ha
              rcases ha with ⟨rfl, rfl⟩; exact fbRun (by simp [armArgInIns])
          | sub =>
            dsimp only at hc
            by_cases h0 : imm == 0#n
            · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
              have him0 : va = 0#n := him ▸ beq_iff_eq.mp h0
              refine armWrFlags_after_scratch hn64 d
                (armDirFallsTo_wp fun {_} p next jmp Q hkQ => ?_) rfl hfr0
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
                rcases hc with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
                have hm1' : va = ~~~0#n := him ▸ beq_iff_eq.mp hm1
                have hnot : (~~~vb) = va - vb := by
                  rw [hm1']; symm; apply BitVec.eq_of_toNat_eq
                  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
                  have hlt := vb.isLt
                  simp [BitVec.toNat_not, BitVec.toNat_sub]
                  rw [show 2 ^ n - vb.toNat + (2 ^ n - 1) = (2 ^ n - 1 - vb.toNat) + 2 ^ n
                      by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                refine armWp_mono (armWrDst_of_eq hn64 d (armOrnNotDir_wp (armWidthOf n) d rb s)
                  ?_ ?_) fun _ ⟨hg, hm, hfr⟩ => ⟨hg, hm, hfr, fun hne => absurd rfl hne⟩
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
                rcases Option.bind_eq_some_iff.mp hc with ⟨⟨ca', ra⟩, ha, hc'⟩
                rcases Option.some.inj hc' with ⟨rfl, rfl⟩
                simp only [armArgInIns, Option.some.injEq, Prod.mk.injEq] at ha
                rcases ha with ⟨rfl, rfl⟩; exact fbRun (by simp [armArgInIns])
          | «and» =>
            dsimp only at hc
            by_cases hval : armIsValidLogicalImm (armWidthOf n) (imm.setWidth 64) = true
            · simp only [hval, ↓reduceIte] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨dir, hdir, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              refine armWrFlags_after_scratch hn64 d ?_ rfl hfr0
              have hc64 : (imm.setWidth 64).setWidth n = va := by
                rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, him]
              simpa [armBinEval, hrb, hc64, BitVec.and_comm] using
                armLogicImmFlagsDir_wp hn3264 d rb (imm.setWidth 64) hdir s
            · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨⟨ca', ra⟩, ha, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl⟩
              simp only [armArgInIns, Option.some.injEq, Prod.mk.injEq] at ha
              rcases ha with ⟨rfl, rfl⟩; exact fbRun (by simp [armArgInIns])
  cases k with
  | or | xor | mul => dsimp only [armBinOpFlagsIns] at hc; exact runNonFlag hc
  | add | sub | «and» =>
    dsimp only [armBinOpFlagsIns] at hc
    cases hfa : (!true)
    · rw [hfa] at hc
      cases hfl : (!(n == 32 || n == 64) || armUsePlainBin vh pa pb)
      · simp only [Bool.false_eq_true, ↓reduceIte, hfl] at hc
        have hn3264 : n = 32 ∨ n = 64 := by
          have h1 : (n == 32 || n == 64) = true := by
            cases h : (n == 32 || n == 64) <;> simp_all
          simpa [Bool.or_eq_true, beq_iff_eq] using h1
        exact runFlag
          (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
          hn3264 hc
      · simp only [Bool.false_eq_true, ↓reduceIte, hfl] at hc
        exact runNonFlag hc
    · simp at hfa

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
  split at hfl; · cases hfl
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

end LeanQbe.T.Arm64
