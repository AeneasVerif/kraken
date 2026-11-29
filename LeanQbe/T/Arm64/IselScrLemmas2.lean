module

public import LeanQbe.T.Arm64.IselScrLemmas1
import LeanQbe.T.Arm64.IselFlagHooksLemmas

/-!
# AArch64 Wave 6.2-A Zero-Extension & `armOpScr` Proofs — Part 2

Verifies:
* `armSetcc_zext`, `armTestOp_zext`, `armCmpMem_zext`, `armShiftCmp_zext`, `armOp_zext` (`OPT-10a`)
* `armBinOpScr_wp`, `armSelectOpScr_wp`, `armCmpOpScr_wp` (`OPT-7b` scratch-constant reuse)
* `armOpScr_spec` and `armOpScr_noLab` (`GprTarget.opScr_spec`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-! ## 1. `AbiGprHolds` Zero-Extension Specifications (`OPT-10a`) -/

private theorem abiGprHolds_bool_01 {v : BitVec 64} {b : Bool} (h : v = BitVec.ofNat 64 b.toNat) :
    AbiGprHolds v .bool b := by
  cases b <;> simp [AbiGprHolds, h]

private theorem setWidth64_of_zext {m n : Nat} (hle : m ≤ n) (va : BitVec m) :
    va.setWidth 64 = (va.setWidth n).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hin : i < n
  · simp [hin]
  · have him : ¬ (i < m) := fun h => hin (Nat.lt_of_lt_of_le h hle)
    simp [hin, BitVec.getLsbD_of_ge va i (Nat.le_of_not_lt him)]

theorem armSetcc_zext (_ : armGpr.zeroExtSetcc = true) {h : Host} {k : Nat}
    {rd : Reg} {c : ArmCond} {s : MachineData} {post : MachineState → Prop}
    (_ : rd ∉ armScratch) :
    armMach.FallsTo armCondReads h k (armGpr.setcc rd c) (rd :: armScratch) [] FlagMask.none s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) .bool (armMach.evalCond s c) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  refine armFallsTo_of_wp ?_
  cases rd with
  | reg d =>
    refine armWp_mono (armCset64_wp d c s) ?_
    rintro s' rfl
    refine ⟨⟨abiGprHolds_bool_01 (get_wr_same s d _), rfl⟩,
      frame_wr d _ List.mem_cons_self FlagMask.none⟩
  | SP =>
    refine armWp_cons (armCset64_wp .X16 c s) ?_
    rintro s₁ rfl
    refine armWp_mono (armMovToSp_wp .X16 (wr s .X16 _)) ?_
    rintro s' rfl
    refine ⟨⟨abiGprHolds_bool_01 (by simp [get_sp, get_wr_same]), rfl⟩,
      armFrame_status_eq (fun r hr => ?_) rfl⟩
    simp only [List.mem_cons, armScratch, List.not_mem_nil, or_false, not_or] at hr
    cases r with
    | SP => exact absurd rfl hr.1
    | reg xr =>
      have hx : .X16 ≠ xr := fun e => hr.2.1 (congrArg XRegOrSp.reg e.symm)
      simp only [get_reg]
      exact congrArg UInt64.toBitVec (Reg64s.getXReg_setXReg_of_ne s.regs .X16 xr _ hx)

theorem armTestOp_zext (_ : armGpr.zeroExtBoolCmp = true) {h : Host} {k w : Nat} {neg : Bool}
    {pa pb : PArg Reg Empty ArmCond (.bits w)} {rd : Reg} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec w} {s : MachineData} {post : MachineState → Prop}
    (hc : armGpr.testOp w neg pa pb (.gpr rd) = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ armScratch) (hrd : rd ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits w) pa va) (hpb : armMach.PArgHolds s (.bits w) pb vb) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) .bool
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  refine armFallsTo_of_wp (armWp_mono (armTestOp_wp neg pa pb (.gpr rd) hc hargs
    (by simpa using hrd) hpa hpb) ?_)
  rintro s' ⟨⟨_, habi, _⟩, hdm, hfr⟩
  exact ⟨⟨habi rd rfl, hdm⟩, by simpa using hfr⟩

theorem armCmpMem_zext (_ : armGpr.zeroExtBoolCmp = true) {h : Host} {k : Nat}
    {co : CmpOp} {w : Nat} {a : AddrArg Reg} {pb : PArg Reg Empty ArmCond (.bits w)}
    {rd : Reg} {c : List Directive} {clob : FlagMask} {va vb : BitVec w}
    {s : MachineData} {post : MachineState → Prop}
    (hc_in : armGpr.cmpMem co w a pb (.gpr rd) = some (c, clob))
    (hargs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ armScratch) (_hrd : rd ∉ armScratch)
    (hload : loadVal (armMach.mem s) (.bits w) (a.eval (armMach.getGpr s)) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) .bool (co.evalBits va vb) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  refine armFallsTo_of_wp (armWp_mono (armCmpMem_core_wp hc hargs hload hpb) ?_)
  rintro s' ⟨_, habi, _, hdm, hfr⟩
  exact ⟨⟨habi rd rfl, hdm⟩, by simpa using hfr⟩

theorem armShiftCmp_zext (_ : armGpr.zeroExtBoolCmp = true) {h : Host} {k : Nat}
    {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : AluShift} {n : Nat} {lhsShift : Bool}
    {rd : Reg} {c : List Directive} {clob : FlagMask} {va vb : BitVec w}
    {s : MachineData} {post : MachineState → Prop}
    (hc : armGpr.shiftCmp o w ra rb sh n lhsShift (.gpr rd) = some (c, clob))
    (_ : ra ∉ armScratch) (_ : rb ∉ armScratch) (_hrd : rd ∉ armScratch)
    (hpa : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hpb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits lhs rhs) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  refine armFallsTo_of_wp (armWp_mono (armShiftedCmp_wp hc hpa hpb) ?_)
  rintro s' ⟨_, habi, _, hdm, hfr⟩
  have hsh : (armAluShift sh).eval = @sh.eval w := by funext v m; cases sh <;> rfl
  refine ⟨⟨?_, hdm⟩, by simpa using hfr⟩
  cases lhsShift <;> simpa [hsh] using habi rd rfl

private theorem armArgInScr_nil {tmp : XReg} {n : Nat} (pa : PArg Reg Empty ArmCond (.bits n)) :
    (armArgInScr [] tmp pa).map (fun (ca, ra, _) => (ca, ra)) = armArgInIns tmp pa := by
  cases pa with
  | imm c => simp [armArgInScr, armMovImmScr, armHasScr, armArgInIns]
  | gpr r => cases r <;> rfl
  | vec v => exact v.elim

/-! ## 2. Scratch-Aware ALU, Select, Compare & Fallback Proofs (`OPT-7b`) -/

private theorem armWrDstScr_wp [Host] {n : Nat} (hn64 : n ≤ 64) {d : XReg}
    (hd : XRegOrSp.reg d ∉ armScratch) {val64 : BitVec 64} {target : BitVec n}
    {scrA : List (Reg × BitVec 64)} {p : List Directive} {s sx : MachineData}
    (hwp : _root_.Program.wp p (fun s' => s' = wr sx d val64) (fun _ _ => False) sx)
    (hdm : sx.dmem = s.dmem)
    (hfr : armMach.Frame armCondReads s sx armScratch [] maskNone)
    (hsc : ScrOk armMach armScratch scrA sx)
    (hv : val64.setWidth n = target) (hv32 : n = 32 → val64 = target.setWidth 64) :
    _root_.Program.wp p (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n target ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      ScrOk armMach armScratch scrA s' ∧
      s'.regs.getXReg .X16 = sx.regs.getXReg .X16) (fun _ _ => False) sx := by
  have hd16 : .X16 ≠ d := (xreg_ne_scratch_of_not_mem hd).1.symm
  refine armWp_mono hwp ?_; rintro s' rfl
  refine ⟨⟨⟨hn64, by simpa [get_wr_same] using hv⟩, fun hn32 => by
      simpa [get_wr_same] using hv32 hn32⟩,
    hdm, armFrame_scratch_wr hfr (frame_wr d _ List.mem_cons_self maskNone),
    scrOk_wr_nonScr hsc hd, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16.symm⟩

private theorem armBinOpScr_logicImm_wp [Host] {scr : List (Reg × BitVec 64)}
    (k : ArmBinK) {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData} (hd : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (isSwap : Bool) (rx : XReg) (imm : BitVec n) (wlog : RegWidth) (c64 : BitVec 64) {dir : Instr}
    (hklog : k = .and ∨ k = .or ∨ k = .xor)
    (hwlog : wlog = armWidthOf n ∨ (n = 8 ∨ n = 16) ∧ wlog = .W32)
    (hc64 : c64.setWidth n = imm) (hc64_32 : n = 32 → c64.setWidth 32 = imm.setWidth 32)
    (hdir : armLogicImmDirI k wlog d rx (Int64.ofBitVec c64) = some dir)
    (hps : if isSwap then
      (armMach.PArgHolds s (.bits n) (.imm imm) va ∧
        armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) vb)
     else
      (armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) va ∧
        armMach.PArgHolds s (.bits n) (.imm imm) vb))
    (hc' : c = [dir]) (hclob : clob = maskNone) (hsce : scrOut = scr) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      ScrOk armMach armScratch scrOut s' ∧
      (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
        s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
  subst hc' hclob hsce
  simp only [emitClean_cons, emitClean_nil]
  have hcomm : ∀ {m : Nat} (x y : BitVec m), armBinEval k x y = armBinEval k y x := by
    intro m x y; rcases hklog with rfl | rfl | rfl <;>
      simp only [armBinEval, BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm]
  have hnwl : n ≤ wlog.bits := by
    rcases hwlog with rfl | ⟨hn816, rfl⟩; exact hnw; rcases hn816 with rfl | rfl <;> decide
  have himmw : (c64.setWidth wlog.bits).setWidth n = imm := by
    rw [BitVec.setWidth_setWidth_of_le _ hnwl, hc64]
  have hsetWlog : ∀ x y : BitVec wlog.bits,
      x.setWidth n = va → y.setWidth n = vb →
      ((armBinEval k x y).setWidth 64).setWidth n = armBinEval k va vb := fun x y hx hy => by
    rw [BitVec.setWidth_setWidth_of_le _ hn64]; subst hx hy
    rcases hklog with rfl | rfl | rfl <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp [hi, Nat.lt_of_lt_of_le hi hnwl, armBinEval]
  have hsetZWlog : ∀ x y : BitVec wlog.bits,
      x.setWidth n = va → y.setWidth n = vb →
      n = 32 → (armBinEval k x y).setWidth 64 = (armBinEval k va vb).setWidth 64 := by
    intro x y hx hy hn32; subst hn32
    rcases hwlog with rfl | ⟨hn816, _⟩
    · have hw32 : (armWidthOf 32).bits = 32 := rfl
      revert x y hx hy; rw [hw32]
      intro x y hx hy; simp only [BitVec.setWidth_eq] at hx hy; rw [hx, hy]
    · rcases hn816 with h | h <;> cases h
  refine armWp_mono (armWrDstScr_wp hn64 hd (armLogicImm_wp k wlog d rx c64 dir hdir s)
      rfl hfr0 hscr ?_ ?_)
    fun s' ⟨hg, hm, hf, hsc, hx16⟩ => ⟨hg, hm, hf, hsc, fun _ => hx16⟩
  · cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hps
    · have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.1.2
      have him : imm = vb := by simpa [Machine.PArgHolds] using hps.2
      exact hsetWlog _ _ (by rw [BitVec.setWidth_setWidth_of_le _ hnwl, hra])
        (by rw [himmw, him])
    · have hrb : (s.regs.getXReg rx).toBitVec.setWidth n = vb := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.2.2
      have him : imm = va := by simpa [Machine.PArgHolds] using hps.1
      rw [hcomm ((s.regs.getXReg rx).toBitVec.setWidth _) _]
      exact hsetWlog _ _ (by rw [himmw, him])
        (by rw [BitVec.setWidth_setWidth_of_le _ hnwl, hrb])
  · intro hn32; subst hn32
    rcases hwlog with rfl | ⟨h8 | h16, _⟩ <;> try contradiction
    have hcw : c64.setWidth (armWidthOf 32).bits = imm := by
      simpa [RegWidth.bits, MemWidth.bits, armWidthOf, BitVec.setWidth_eq] using hc64_32 rfl
    cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hps
    · have hra : (s.regs.getXReg rx).toBitVec.setWidth 32 = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.1.2
      have him : imm = vb := by simpa [Machine.PArgHolds] using hps.2
      exact hsetZWlog _ _ (by rw [BitVec.setWidth_setWidth_of_le _ hnwl, hra])
        (by rw [hcw, him]; exact BitVec.setWidth_eq _) rfl
    · have hrb : (s.regs.getXReg rx).toBitVec.setWidth 32 = vb := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.2.2
      have him : imm = va := by simpa [Machine.PArgHolds] using hps.1
      rw [hcomm ((s.regs.getXReg rx).toBitVec.setWidth _) _]
      exact hsetZWlog _ _ (by rw [hcw, him]; exact BitVec.setWidth_eq _)
        (by rw [BitVec.setWidth_setWidth_of_le _ hnwl, hrb]) rfl

private theorem armBinOpScr_mulImm_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (d r : XReg) (imm : BitVec n) {vr : BitVec n} {s : MachineData}
    (hd : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hr : (s.regs.getXReg r).toBitVec.setWidth n = vr) (hrS : XRegOrSp.reg r ∉ armScratch) :
    let res := armMulRegImmScrIns scr (armWidthOf n) d r imm
    _root_.Program.wp (emitClean res.1) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (vr * imm) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      ScrOk armMach armScratch res.2 s' ∧
      s'.regs.getXReg .X16 = s.regs.getXReg .X16) (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have hd16 : .X16 ≠ d := (xreg_ne_scratch_of_not_mem hd).1.symm
  have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
  have find?_some_prop' : ∀ {α : Type} (p : α → Bool) {l : List α} {a : α},
      l.find? p = some a → p a = true := by
    intro α p l a h
    induction l with
    | nil => simp at h
    | cons x xs ih =>
      simp only [List.find?] at h; split at h
      · cases h; assumption
      · exact ih h
  have bv_mul_pow2' : ∀ (x : BitVec n) {kshift : Nat},
      kshift < n → x * (1#n <<< kshift) = x <<< kshift := by
    intro x kshift hklt
    have hpow : 2 ^ kshift < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hklt
    have h1 : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by decide)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  dsimp only [armMulRegImmScrIns]
  by_cases hz : imm == 0#n
  · simp only [hz, ↓reduceIte]
    refine armWp_mono (armMovImm_wp d 0#64 s) ?_
    rintro s' rfl
    have h0 : vr * imm = 0#n := by rw [beq_iff_eq.mp hz]; simp
    refine ⟨⟨⟨hn64, ?_⟩, ?_⟩, rfl, frame_wr d _ List.mem_cons_self maskNone,
      scrOk_wr_nonScr hscr hd, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16.symm⟩
    · simp [get_wr_same, h0]
    · intro hn32; subst hn32; simp [get_wr_same, h0]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases hm1 : imm == ~~~0#n
    · simp only [hm1, ↓reduceIte, emitClean_cons, emitClean_nil]
      have himm : imm = ~~~0#n := beq_iff_eq.mp hm1
      have hmul : -vr = vr * ~~~0#n := by
        rw [show (~~~0#n) = (-1#n) from by
          rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> decide]
        simp [BitVec.mul_neg]
      refine armWrDstScr_wp hn64 hd (armSubNegDir_wp (armWidthOf n) d r s) rfl hfr0 hscr ?_ ?_
      · rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
          BitVec.setWidth_setWidth_of_le _ hnw, hr, himm]; exact hmul
      · intro hn32; subst hn32
        rw [show (armWidthOf 32).bits = 32 from rfl, hr, himm, hmul]
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
      cases hp2 : armPow2Shift? imm with
      | some kshift =>
        simp only
        have hfind : (List.range n).find? (fun k => imm == 1#n <<< k) = some kshift := hp2
        have hklt : kshift < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have himm : imm = 1#n <<< kshift :=
          beq_iff_eq.mp (find?_some_prop' (fun k => imm == 1#n <<< k) hfind)
        have hmul : vr <<< kshift = vr * imm := by rw [himm, bv_mul_pow2' vr hklt]
        by_cases hk0 : kshift == 0
        · have hk0' : kshift = 0 := beq_iff_eq.mp hk0
          subst hk0'
          simp only [beq_self_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
          have himm1 : imm = 1#n := by simpa using himm
          refine armWrDstScr_wp hn64 hd (armMovRegDir_wp (armWidthOf n) d r s) rfl hfr0 hscr ?_ ?_
          · rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw,
              hr, himm1]
            simp
          · intro hn32; subst hn32
            rw [show (armWidthOf 32).bits = 32 from rfl, hr, himm1]; simp
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
          have hkltw : kshift < (armWidthOf n).bits := Nat.lt_of_lt_of_le hklt hnw
          have hshw :
              (((s.regs.getXReg r).toBitVec.setWidth
                (armWidthOf n).bits <<< kshift).setWidth 64).setWidth n = vr * imm := by
            rw [BitVec.setWidth_setWidth_of_le _ hn64, ← hmul]
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp [hi, Nat.lt_of_lt_of_le hi hnw, ← hr]
          refine armWrDstScr_wp hn64 hd (armShiftImmDir_wp .shl (armWidthOf n) d r kshift hkltw s)
            rfl hfr0 hscr hshw ?_
          intro hn32; subst hn32
          rw [show (armWidthOf 32).bits = 32 from rfl, hr, hmul]
      | none =>
        simp only
        cases hp21 : armPow2Plus1Shift? imm with
        | some kshift =>
          simp only [emitClean_cons, emitClean_nil]
          have hfind : (List.range n).tail.find?
              (fun k => imm == (1#n <<< k) + 1#n) = some kshift := hp21
          have hklt : kshift < n :=
            List.mem_range.mp (List.mem_of_mem_tail (List.mem_of_find?_eq_some hfind))
          have himm : imm = (1#n <<< kshift) + 1#n :=
            beq_iff_eq.mp (find?_some_prop' (fun k => imm == (1#n <<< k) + 1#n) hfind)
          have hmul : vr + (vr <<< kshift) = vr * imm := by
            rw [himm, BitVec.mul_add, BitVec.mul_one, bv_mul_pow2' vr hklt, BitVec.add_comm]
          have hkltw : kshift < (armWidthOf n).bits := Nat.lt_of_lt_of_le hklt hnw
          refine armWrDstScr_wp hn64 hd (armAddShiftLslDir_wp (armWidthOf n) d r r kshift hkltw s)
            rfl hfr0 hscr ?_ ?_
          · rw [BitVec.setWidth_setWidth_of_le _ hn64, ← hmul]
            have haddw : ∀ (x y : BitVec (armWidthOf n).bits),
                (x + y).setWidth n = x.setWidth n + y.setWidth n := fun x y => by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hnw)]
            rw [haddw, BitVec.setWidth_setWidth_of_le _ hnw, hr]
            congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp [hi, Nat.lt_of_lt_of_le hi hnw, ← hr]
          · intro hn32; subst hn32
            rw [show (armWidthOf 32).bits = 32 from rfl, hr, hmul]
        | none =>
          simp only
          generalize hmov : armMovImmScr scr .X17 (imm.setWidth 64) = ms
          rcases ms with ⟨cim, scr''⟩
          have ha : armArgInScr scr .X16 (.gpr (.reg r) : PArg Reg Empty ArmCond (.bits n)) =
              some ([], r, scr) := rfl
          have hb : armArgInScr scr .X17 (.imm imm : PArg Reg Empty ArmCond (.bits n)) =
              some (cim, .X17, scr'') := by simp [armArgInScr, hmov]
          have hpa' : armMach.PArgHolds s (.bits n) (.gpr (.reg r)) vr := ⟨hn64, hr⟩
          have hpb' : armMach.PArgHolds s (.bits n) (.imm imm) imm := rfl
          have hga' : ∀ r' ∈ (PArg.gpr (.reg r) : PArg Reg Empty ArmCond (.bits n)).gprs,
              r' ∉ armScratch := by simpa [PArg.gprs] using hrS
          rw [emitClean_append, emitClean_cons, emitClean_nil]
          refine armWp_append
            (armArgs2Scr_wp hn64 hn64 ha hb hpa' hpb' hga' (by simp [PArg.gprs]) hscr) ?_
          rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂, hscr₂, hx16_2⟩
          refine armWp_mono
            (armWrDstScr_wp hn64 hd (armBinDir_wp .mul (armWidthOf n) d r .X17 s₂)
              hd₂ hfr₂ hscr₂ ?_ ?_)
            fun s' ⟨hg, hm, hf, hsc, hx16'⟩ => ⟨hg, hm, hf, hsc, hx16'.trans (hx16_2 ⟨r, rfl⟩)⟩
          · rw [BitVec.setWidth_setWidth_of_le _ hn64]
            have h1 :=
              BitVec.setWidth_setWidth_of_le (s₂.regs.getXReg r).toBitVec hnw |>.trans hra
            have h2 :=
              BitVec.setWidth_setWidth_of_le (s₂.regs.getXReg .X17).toBitVec hnw |>.trans hrb
            rw [← h1, ← h2]
            apply BitVec.eq_of_toNat_eq
            simp [armBinEval, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hnw)]
          · intro hn32; subst hn32
            rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb]; rfl

theorem armBinOpScr_wp [Host] {scr : List (Reg × BitVec 64)} (k : ArmBinK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hc : armBinOpScrIns scr k n pa pb d = some (c, clob, scrOut))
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
        s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
  dsimp only [armBinOpScrIns] at hc; split at hc
  · simp at hc
  · rename_i hn; replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    have hnw := mem_armWidths_le_armWidth hn
    have hd16 : .X16 ≠ d := (xreg_ne_scratch_of_not_mem hd).1.symm
    have wrDstScr := @armWrDstScr_wp _ n hn64 d hd
    have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
    have hset : ∀ x y : BitVec (armWidthOf n).bits,
        x.setWidth n = va → y.setWidth n = vb →
        ((armBinEval k x y).setWidth 64).setWidth n = armBinEval k va vb := fun x y hx hy => by
      rw [BitVec.setWidth_setWidth_of_le _ hn64]
      rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> cases k <;>
        simp only [armBinEval] at hx hy ⊢
      all_goals first
        | (subst hx hy; exact setWidth_sub_of_le hnw x y)
        | (rw [← hx, ← hy]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul,
            Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hnw)])
        | (subst hx hy; apply BitVec.eq_of_getLsbD_eq; intro i hi;
           simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
             BitVec.getLsbD_xor, hi, armWidthOf])
    have hsetZ : ∀ x y : BitVec (armWidthOf n).bits,
        x.setWidth n = va → y.setWidth n = vb →
        n = 32 → (armBinEval k x y).setWidth 64 = (armBinEval k va vb).setWidth 64 := by
      intro x y hx hy hn32; subst hn32
      have hw : (armWidthOf 32).bits = 32 := rfl
      revert x y hx hy; rw [hw]
      intro x y hx hy; simp only [BitVec.setWidth_eq] at hx hy; rw [hx, hy]
    have fallback : ∀ {ca ra scr₁ cb rb scr₂},
        armArgInScr scr .X16 pa = some (ca, ra, scr₁) →
        armArgInScr scr₁ .X17 pb = some (cb, rb, scr₂) →
        c = ca ++ cb ++ [armBinDirI k (armWidthOf n) d ra rb] → clob = maskNone →
        scrOut = scr₂ →
        ((k = .mul ∧ ∃ rx, pb = .gpr (.reg rx)) → ∃ rx, pa = .gpr (.reg rx)) →
        _root_.Program.wp (emitClean c) (fun s' =>
          GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
          ScrOk armMach armScratch scrOut s' ∧
          (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
            s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
      intro ca ra scr₁ cb rb scr₂ ha hb hceq hclob hsce hOk16; subst hceq hclob hsce
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armArgs2Scr_wp hn64 hn64 ha hb hpa hpb hga hgb hscr) ?_
      rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂, hscr₂, hx16_2⟩
      refine armWp_mono (wrDstScr (armBinDir_wp k (armWidthOf n) d ra rb s₂) hd₂ hfr₂ hscr₂
        (hset _ _ (by rwa [BitVec.setWidth_setWidth_of_le _ hnw])
          (by rwa [BitVec.setWidth_setWidth_of_le _ hnw]))
        (hsetZ _ _ (by rwa [BitVec.setWidth_setWidth_of_le _ hnw])
          (by rwa [BitVec.setWidth_setWidth_of_le _ hnw]))) ?_
      rintro s' ⟨hgz, hdm', hfr', hscr', hx16'⟩
      refine ⟨hgz, hdm', hfr', hscr', ?_⟩
      rintro (hpaReg | hmul)
      · exact hx16'.trans (hx16_2 hpaReg)
      · exact hx16'.trans (hx16_2 (hOk16 hmul))
    have hfbRun : (armArgInScr scr .X16 pa >>= fun a => armArgInScr a.2.2 .X17 pb >>= fun b =>
        some (a.1 ++ b.1 ++ [armBinDirI k (armWidthOf n) d a.2.1 b.2.1], maskNone, b.2.2)) =
          some (c, clob, scrOut) →
        ((k = .mul ∧ ∃ rx, pb = .gpr (.reg rx)) → ∃ rx, pa = .gpr (.reg rx)) →
        _root_.Program.wp (emitClean c) (fun s' =>
          GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
          ScrOk armMach armScratch scrOut s' ∧
          (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
            s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := fun h hOk16 => by
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨ca, ra, scr₁⟩, ha, ⟨cb, rb, scr₂⟩, hb, rfl, rfl, rfl⟩
      exact fallback ha hb rfl rfl rfl hOk16
    have addSubImmStep : ∀ (isSub isSwap : Bool) (_hvalid : isSub = false ∨ isSwap = false)
        (rx : XReg) (imm : BitVec n) {dir : Instr},
        armAddSubImmI? isSub (armWidthOf n) d rx imm = some dir →
        (if isSub then k = .sub else k = .add) →
        (if isSwap then
          (armMach.PArgHolds s (.bits n) (.imm imm) va ∧
            armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) vb)
         else
          (armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) va ∧
            armMach.PArgHolds s (.bits n) (.imm imm) vb)) →
        c = [dir] → clob = maskNone → scrOut = scr →
        _root_.Program.wp (emitClean c) (fun s' =>
          GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
          ScrOk armMach armScratch scrOut s' ∧
          (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
            s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
      intro isSub isSwap hvalid rx imm dir hdir hk' hps hc' hclob hsce
      subst hc' hclob hsce
      simp only [emitClean_cons, emitClean_nil]
      refine armWp_mono (armAddSubImmI_wp hn64 hnw (fun e => e ▸ rfl) isSub d rx imm hdir s) ?_
      rintro s' ⟨val64, rfl, hval, hvalZ⟩
      refine ⟨⟨⟨hn64, ?_⟩, fun hn32 => ?_⟩, rfl, frame_wr d _ List.mem_cons_self maskNone,
        scrOk_wr_nonScr hscr hd, fun _ => Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16.symm⟩
      · cases isSub <;> simp only [↓reduceIte, Bool.false_eq_true] at hk' hval <;> subst hk'
        · cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hps
          · have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.1.2
            have him : imm = vb := by simpa [Machine.PArgHolds] using hps.2
            simpa [get_wr_same, armBinEval, hra, him] using hval
          · have hrb : (s.regs.getXReg rx).toBitVec.setWidth n = vb := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.2.2
            have him : imm = va := by simpa [Machine.PArgHolds] using hps.1
            simpa [get_wr_same, armBinEval, hrb, him, BitVec.add_comm] using hval
        · cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hps
          · have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.1.2
            have him : imm = vb := by simpa [Machine.PArgHolds] using hps.2
            simpa [get_wr_same, armBinEval, hra, him] using hval
          · rcases hvalid with h | h <;> cases h
      · have hz := hvalZ hn32; subst hn32
        cases isSub <;> simp only [↓reduceIte, Bool.false_eq_true] at hk' hz <;> subst hk'
        · cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hps
          · have hra : (s.regs.getXReg rx).toBitVec.setWidth 32 = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.1.2
            have him : imm = vb := by simpa [Machine.PArgHolds] using hps.2
            simpa [get_wr_same, armBinEval, hra, him, BitVec.setWidth_eq] using hz
          · have hrb : (s.regs.getXReg rx).toBitVec.setWidth 32 = vb := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.2.2
            have him : imm = va := by simpa [Machine.PArgHolds] using hps.1
            simpa [get_wr_same, armBinEval, hrb, him, BitVec.setWidth_eq, BitVec.add_comm] using hz
        · cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hps
          · have hra : (s.regs.getXReg rx).toBitVec.setWidth 32 = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.1.2
            have him : imm = vb := by simpa [Machine.PArgHolds] using hps.2
            simpa [get_wr_same, armBinEval, hra, him, BitVec.setWidth_eq] using hz
          · rcases hvalid with h | h <;> cases h
    have logicImmStep := @armBinOpScr_logicImm_wp _ scr k n hn pa pb d va vb c clob scrOut s hd hscr
    have armMulRegImmScr_wp := fun r imm {vr} hr hrS =>
      @armBinOpScr_mulImm_wp _ scr n hn d r imm vr s hd hscr hr hrS
    cases k with
    | mul =>
      cases pa with
      | vec vr => exact vr.elim
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm _ => dsimp only at hc; exact hfbRun hc (fun ⟨_, _, h⟩ => by cases h)
        | gpr r => cases r with
          | SP => dsimp only at hc; simp [armArgInScr] at hc
          | reg rb =>
            dsimp only at hc
            rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
            have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
            have hca : ca = va := hpa
            have hgb' : XRegOrSp.reg rb ∉ armScratch := hgb (.reg rb) (by simp [PArg.gprs])
            have hmul := armMulRegImmScr_wp rb ca hrb hgb'
            refine armWp_mono hmul fun s' ⟨hg, hm, hfr, hsc, hx16⟩ =>
              ⟨?_, hm, hfr, hsc, fun _ => hx16⟩
            simpa only [armBinEval, hca, BitVec.mul_comm] using hg
      | gpr r => cases r with
        | SP => dsimp only at hc; simp [armArgInScr] at hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => dsimp only at hc; exact hfbRun hc (fun _ => ⟨ra, rfl⟩)
          | imm cb =>
            dsimp only at hc
            rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
            have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            have hcb : cb = vb := hpb
            have hga' : XRegOrSp.reg ra ∉ armScratch := hga (.reg ra) (by simp [PArg.gprs])
            have hmul := armMulRegImmScr_wp ra cb hra hga'
            refine armWp_mono hmul fun s' ⟨hg, hm, hfr, hsc, hx16⟩ =>
              ⟨?_, hm, hfr, hsc, fun _ => hx16⟩
            simpa only [armBinEval, hcb] using hg
    | and | or | xor =>
      cases pa with
      | vec vr => exact vr.elim
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm _ => dsimp only at hc; exact hfbRun hc (fun ⟨_, _, h⟩ => by cases h)
        | gpr r => cases r with
          | SP => dsimp only at hc; simp [armArgInScr] at hc
          | reg rb =>
            dsimp only at hc; split at hc
            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨dir, hdir, rfl, rfl, rfl⟩
              exact logicImmStep true rb ca (armWidthOf n) (ca.setWidth 64)
                (by
                  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                    exact Or.inr (Or.inr rfl))
                (Or.inl rfl) (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
                (fun hn32 => by
                  subst hn32; rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq])
                (congrArg some hdir) ⟨hpa, hpb⟩ rfl rfl rfl
            · split at hc
              · next h816 =>
                have hn816 : n = 8 ∨ n = 16 := by
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h816; exact h816.1
                simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨dir, hdir, rfl, rfl, rfl⟩
                exact logicImmStep true rb ca .W32 (ca.signExtend 64)
                  (by
                    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                      exact Or.inr (Or.inr rfl))
                  (Or.inr ⟨hn816, rfl⟩)
                  (by
                    rcases hn816 with rfl | rfl <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
                      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
                        show i < 64 by omega, decide_true, Bool.true_and, ↓reduceIte])
                  (fun hn32 => by rcases hn816 with h | h <;> cases (h.symm.trans hn32))
                  (congrArg some hdir) ⟨hpa, hpb⟩ rfl rfl rfl
              · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨⟨ca', ra, scr'⟩, ha, rfl, rfl, rfl⟩
                exact fallback (cb := []) (rb := rb) (scr₂ := scr') ha rfl (by simp) rfl rfl
                  (fun ⟨h, _⟩ => by cases h)
      | gpr r => cases r with
        | SP => dsimp only at hc; simp [armArgInScr] at hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => dsimp only at hc; exact hfbRun hc (fun _ => ⟨ra, rfl⟩)
          | imm cb =>
            dsimp only at hc; split at hc
            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨dir, hdir, rfl, rfl, rfl⟩
              exact logicImmStep false ra cb (armWidthOf n) (cb.setWidth 64)
                (by
                  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                    exact Or.inr (Or.inr rfl))
                (Or.inl rfl) (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
                (fun hn32 => by
                  subst hn32; rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq])
                (congrArg some hdir) ⟨hpa, hpb⟩ rfl rfl rfl
            · split at hc
              · next h816 =>
                have hn816 : n = 8 ∨ n = 16 := by
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h816; exact h816.1
                simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨dir, hdir, rfl, rfl, rfl⟩
                exact logicImmStep false ra cb .W32 (cb.signExtend 64)
                  (by
                    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                      exact Or.inr (Or.inr rfl))
                  (Or.inr ⟨hn816, rfl⟩)
                  (by
                    rcases hn816 with rfl | rfl <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
                      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
                        show i < 64 by omega, decide_true, Bool.true_and, ↓reduceIte])
                  (fun hn32 => by rcases hn816 with h | h <;> cases (h.symm.trans hn32))
                  (congrArg some hdir) ⟨hpa, hpb⟩ rfl rfl rfl
              · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨⟨cb', rb, scr'⟩, hb, rfl, rfl, rfl⟩
                exact fallback (ca := []) (ra := ra) (scr₁ := scr) rfl hb rfl rfl rfl
                  (fun ⟨h, _⟩ => by cases h)
    | add =>
      cases pa with
      | vec vr => exact vr.elim
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm _ => dsimp only at hc; exact hfbRun hc (fun ⟨_, _, h⟩ => by cases h)
        | gpr r => cases r with
          | SP => dsimp only at hc; simp [armArgInScr] at hc
          | reg rb =>
            dsimp only at hc
            rcases option_none_or_some (armAddSubImmI? false (armWidthOf n) d rb ca) with
              hnone | ⟨dir, hdir⟩
            · simp only [hnone, bind, Option.bind_eq_some_iff, Option.some.injEq,
                Prod.mk.injEq] at hc
              rcases hc with ⟨⟨ca', ra, scr'⟩, ha, rfl, rfl, rfl⟩
              exact fallback (cb := []) (rb := rb) (scr₂ := scr') ha rfl (by simp) rfl rfl
                (fun ⟨h, _⟩ => by cases h)
            · simp only [hdir, Option.some.injEq, Prod.mk.injEq] at hc
              exact addSubImmStep false true (Or.inl rfl) rb ca hdir rfl ⟨hpa, hpb⟩
                hc.1.symm hc.2.1.symm hc.2.2.symm
      | gpr r => cases r with
        | SP => dsimp only at hc; simp [armArgInScr] at hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => dsimp only at hc; exact hfbRun hc (fun _ => ⟨ra, rfl⟩)
          | imm cb =>
            dsimp only at hc
            rcases option_none_or_some (armAddSubImmI? false (armWidthOf n) d ra cb) with
              hnone | ⟨dir, hdir⟩
            · simp only [hnone, bind, Option.bind_eq_some_iff, Option.some.injEq,
                Prod.mk.injEq] at hc
              rcases hc with ⟨⟨cb', rb, scr'⟩, hb, rfl, rfl, rfl⟩
              exact fallback (ca := []) (ra := ra) (scr₁ := scr) rfl hb rfl rfl rfl
                (fun ⟨h, _⟩ => by cases h)
            · simp only [hdir, Option.some.injEq, Prod.mk.injEq] at hc
              exact addSubImmStep false false (Or.inl rfl) ra cb hdir rfl ⟨hpa, hpb⟩
                hc.1.symm hc.2.1.symm hc.2.2.symm
    | sub =>
      cases pa with
      | vec vr => exact vr.elim
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm _ => dsimp only at hc; exact hfbRun hc (fun ⟨_, _, h⟩ => by cases h)
        | gpr r => cases r with
          | SP => dsimp only at hc; simp [armArgInScr] at hc
          | reg rb =>
            dsimp only at hc
            by_cases hca0 : ca == 0#n
            · simp only [hca0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
              have hva0 : va = 0#n := hpa.symm.trans (beq_iff_eq.mp hca0)
              have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
                simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
              refine armWp_mono (wrDstScr (armSubNegDir_wp (armWidthOf n) d rb s) rfl
                  hfr0 hscr ?_ ?_)
                fun s' ⟨hg, hm, hf, hsc, hx⟩ => ⟨hg, hm, hf, hsc, fun _ => hx⟩
              · rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
                  BitVec.setWidth_setWidth_of_le _ hnw, hrb]
                simp [armBinEval, hva0]
              · intro hn32; subst hn32
                rw [show (armWidthOf 32).bits = 32 from rfl, hrb]; simp [armBinEval, hva0]
            · simp only [hca0, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hcan1 : ca == ~~~0#n
              · simp only [hcan1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨rfl, rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
                have hvan1 : va = ~~~0#n := hpa.symm.trans (beq_iff_eq.mp hcan1)
                have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
                  simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
                have hnot0 : ∀ z : BitVec n, (~~~0#n) - z = ~~~z := fun z => by
                  apply BitVec.eq_of_toNat_eq
                  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
                  have hlt := z.isLt
                  simp [BitVec.toNat_not, BitVec.toNat_sub]
                  rw [show 2 ^ n - z.toNat + (2 ^ n - 1) = (2 ^ n - 1 - z.toNat) + 2 ^ n by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                refine armWp_mono (wrDstScr (armOrnNotDir_wp (armWidthOf n) d rb s) rfl
                    hfr0 hscr ?_ ?_)
                  fun s' ⟨hg, hm, hf, hsc, hx⟩ => ⟨hg, hm, hf, hsc, fun _ => hx⟩
                · rw [BitVec.setWidth_setWidth_of_le _ hn64]; dsimp only [armBinEval]
                  rw [hvan1, hnot0]
                  apply BitVec.eq_of_getLsbD_eq; intro i hi
                  rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;>
                    simp [hi, armWidthOf, ← hrb]
                · intro hn32; subst hn32
                  rw [show (armWidthOf 32).bits = 32 from rfl, hrb]; dsimp only [armBinEval]
                  rw [hvan1, hnot0]
              · simp only [hcan1, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff,
                  Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨⟨ca', ra, scr'⟩, ha, rfl, rfl, rfl⟩
                exact fallback (cb := []) (rb := rb) (scr₂ := scr') ha rfl (by simp) rfl rfl
                  (fun ⟨h, _⟩ => by cases h)
      | gpr r => cases r with
        | SP => dsimp only at hc; simp [armArgInScr] at hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => dsimp only at hc; exact hfbRun hc (fun _ => ⟨ra, rfl⟩)
          | imm cb =>
            dsimp only at hc
            rcases option_none_or_some (armAddSubImmI? true (armWidthOf n) d ra cb) with
              hnone | ⟨dir, hdir⟩
            · simp only [hnone, bind, Option.bind_eq_some_iff, Option.some.injEq,
                Prod.mk.injEq] at hc
              rcases hc with ⟨⟨cb', rb, scr'⟩, hb, rfl, rfl, rfl⟩
              exact fallback (ca := []) (ra := ra) (scr₁ := scr) rfl hb rfl rfl rfl
                (fun ⟨h, _⟩ => by cases h)
            · simp only [hdir, Option.some.injEq, Prod.mk.injEq] at hc
              exact addSubImmStep true false (Or.inr rfl) ra cb hdir rfl ⟨hpa, hpb⟩
                hc.1.symm hc.2.1.symm hc.2.2.symm

private theorem armBinOpScrIns_clob_none (scr : List (Reg × BitVec 64)) (k : ArmBinK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hc : armBinOpScrIns scr k n pa pb d = some (c, clob, scrOut)) : clob = maskNone := by
  dsimp only [armBinOpScrIns] at hc
  split at hc; · cases hc
  split at hc <;>
    (simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc;
     repeat (first
       | rfl
       | (split at hc <;> try (cases hc; rfl))
       | (rcases hc with ⟨_, _, hc⟩)
       | (rcases hc with ⟨rfl, rfl, rfl⟩)
       | (cases hc; rfl)))
  all_goals try first | rfl | exact Eq.symm (by assumption)

private theorem armWrFlagsScr_after_scratch [Host] {c : List Directive} {n : Nat} (hn64 : n ≤ 64)
    (d : XReg) (hd : XRegOrSp.reg d ∉ armScratch) {scrA : List (Reg × BitVec 64)}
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
      ScrOk armMach armScratch scrA s' ∧
      s'.regs.getXReg .X16 = s₂.regs.getXReg .X16 ∧
      (maskNZCV ≠ FlagMask.none → FlagCmpOk armMach armGpr s' target 0#n true))
      (fun _ _ => False) s₂ :=
  let hd16 : .X16 ≠ d := (xreg_ne_scratch_of_not_mem hd).1.symm
  armWp_mono hwp fun s' ⟨hregs, hdmem, hz⟩ => by
    have hget : ∀ r, get s' r = get (wr s₂ d (target.setWidth 64)) r := by
      intro r; cases r <;> simp [get, Reg64s.getRegOrSp64, hregs]
    have hgetX : ∀ x : XReg, s'.regs.getXReg x = (wr s₂ d (target.setWidth 64)).regs.getXReg x :=
      fun x => by rw [hregs]
    have hfr' : armMach.Frame armCondReads s₂ s' (.reg d :: armScratch) [] maskNZCV :=
      armFrame_nzcv fun r hr => by
        rw [hget r]; exact get_wr_of_ne s₂ d _ r fun e => hr (e ▸ List.mem_cons_self)
    refine ⟨⟨⟨hn64, ?_⟩, fun hn32 => ?_⟩, hdmem.trans hd₂,
      armFrame_nzcv fun r hr => by
        have h2 := hfr₂.1 r fun hm => hr (List.mem_cons_of_mem _ hm)
        dsimp only [armMach] at h2 ⊢
        rw [hget r, get_wr_of_ne s₂ d _ r fun e => hr (by subst e; exact List.mem_cons_self)]
        exact h2,
      fun p hmem => by
        have h2 := hscr₂ p hmem
        have hnr : p.1 ≠ .reg d := fun e => hd (e ▸ h2.1)
        refine ⟨h2.1, ?_⟩
        dsimp only [armMach] at h2 ⊢
        rw [hget p.1, get_wr_of_ne s₂ d _ p.1 hnr]; exact h2.2,
      ?_, fun _ => flagCmpOk_eqNe_of_status_z hz⟩
    · dsimp only [armMach]
      rw [hget, get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]
    · subst hn32; dsimp only [armMach]; rw [hget, get_wr_same]
    · rw [hgetX .X16]; exact Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16.symm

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
      (fun _ _ => False) s := by
  have runNonFlag : armBinOpScrIns scr k n pa pb d = some (c, clob, scrOut) →
      _root_.Program.wp (emitClean c) (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
        ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16) ∧
        (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
        (fun _ _ => False) s := fun hc' => by
    have hcl : clob = maskNone := armBinOpScrIns_clob_none scr k pa pb d hc'
    exact armWp_mono (armBinOpScr_wp k pa pb d hc' hd hga hgb hscr hpa hpb)
      fun _ ⟨hg, hm, hfr, hs, hx16⟩ => ⟨hg, hm, hfr, hs, hx16, fun hne => absurd hcl hne⟩
  have runFlag : (k = .add ∨ k = .sub ∨ k = .and) → (n = 32 ∨ n = 64) →
      armBinOpFlagsScrCore scr k n pa pb d = some (c, clob, scrOut) →
      _root_.Program.wp (emitClean c) (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
        ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16) ∧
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
          ScrOk armMach armScratch scrOut s' ∧
          (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
            s'.regs.getXReg .X16 = s.regs.getXReg .X16) ∧
          (clob ≠ FlagMask.none → FlagCmpOk armMach armGpr s' (armBinEval k va vb) 0#n true))
          (fun _ _ => False) s := fun h => by
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨ca, ra, scr₁⟩, ha, ⟨cb, rb, scr₂⟩, hb, rfl, rfl, rfl⟩
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armArgs2Scr_wp hn64 hn64 ha hb hpa hpb hga hgb hscr) ?_
      rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂, hscr₂, hx16_2⟩
      refine armWp_mono
        (armWrFlagsScr_after_scratch hn64 d hd (target := armBinEval k va vb) ?_ hd₂ hfr₂ hscr₂) ?_
      · have hwp := armBinDirFlags_wp k hk' (armWidthOf n) d ra rb s₂
        rcases hn3264 with rfl | rfl
        · rw [show armWidthOf 32 = .W32 from rfl] at hwp
          simp only [RegWidth.bits, MemWidth.bits] at hra hrb hwp ⊢
          rw [hra, hrb] at hwp; exact hwp
        · rw [show armWidthOf 64 = .W64 from rfl] at hwp
          simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hra hrb hwp ⊢
          rw [hra, hrb] at hwp; exact hwp
      · rintro s' ⟨hg, hm, hfr, hs, hx16', hfc⟩
        refine ⟨hg, hm, hfr, hs, ?_, hfc⟩
        rintro (hpaReg | ⟨hmul, _⟩)
        · exact hx16'.trans (hx16_2 hpaReg)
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
              refine armWp_mono (armWrFlagsScr_after_scratch hn64 d hd ?_ rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hs, hx16', hfc⟩ =>
                  ⟨hg, hm, hfr, hs, fun _ => hx16', hfc⟩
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
              refine armWp_mono (armWrFlagsScr_after_scratch hn64 d hd ?_ rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hs, hx16', hfc⟩ =>
                  ⟨hg, hm, hfr, hs, (fun _ => hx16'), hfc⟩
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
            by_cases hval : armIsValidLogicalImm (armWidthOf n) (imm.setWidth 64) = true
            · simp only [hval, ↓reduceIte] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨dir, hdir, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              refine armWp_mono (armWrFlagsScr_after_scratch hn64 d hd ?_ rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hs, hx16', hfc⟩ =>
                  ⟨hg, hm, hfr, hs, (fun _ => hx16'), hfc⟩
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
              refine armWp_mono (armWrFlagsScr_after_scratch hn64 d hd ?_ rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hs, hx16', hfc⟩ =>
                  ⟨hg, hm, hfr, hs, (fun h => by
                    rcases h with ⟨rx, hrx⟩ | ⟨hmul, _⟩
                    · cases hrx
                    · cases hmul), hfc⟩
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
              refine armWp_mono (armWrFlagsScr_after_scratch hn64 d hd
                (armDirFallsTo_wp fun {_} p next jmp Q hkQ => ?_) rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hs, hx16', hfc⟩ =>
                  ⟨hg, hm, hfr, hs, (fun h => by
                    rcases h with ⟨rx, hrx⟩ | ⟨hmul, _⟩
                    · cases hrx
                    · cases hmul), hfc⟩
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
                refine armWp_mono (armWrDstScr_wp hn64 hd (armOrnNotDir_wp (armWidthOf n) d rb s)
                  rfl hfr0 hscr ?_ ?_) fun s' ⟨hg, hm, hfr, hs, hx16'⟩ =>
                    ⟨hg, hm, hfr, hs, (fun h => by
                      rcases h with ⟨rx, hrx⟩ | ⟨hmul, _⟩
                      · cases hrx
                      · cases hmul), fun hne => absurd rfl hne⟩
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
            by_cases hval : armIsValidLogicalImm (armWidthOf n) (imm.setWidth 64) = true
            · simp only [hval, ↓reduceIte] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨dir, hdir, hc'⟩
              rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              refine armWp_mono (armWrFlagsScr_after_scratch hn64 d hd ?_ rfl hfr0 hscr)
                fun s' ⟨hg, hm, hfr, hs, hx16', hfc⟩ =>
                  ⟨hg, hm, hfr, hs, (fun h => by
                    rcases h with ⟨rx, hrx⟩ | ⟨hmul, _⟩
                    · cases hrx
                    · cases hmul), hfc⟩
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

private theorem armSelectCondScr_fastImmOne_wp [Host] {scr : List (Reg × BitVec 64)}
    {n : Nat} (hn : n ∈ [8, 16, 32, 64]) (cond : ArmCond) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData} (ca cb : BitVec n)
    (hd : XRegOrSp.reg d ∉ armScratch) (hpc : cond.interp s.status = vc)
    (hscr : ScrOk armMach armScratch scr s) (hca : ca = va) (hcb : cb = vb)
    (op : Nat) (isSwap : Bool) (tmp : XReg) (htmp : XRegOrSp.reg tmp ∈ armScratch)
    {ca' : List Instr} {ra : XReg} {scr' : List (Reg × BitVec 64)}
    (himm : (if isSwap then va else vb) = match op with | 0 => 0#n | 1 => 1#n | _ => ~~~0#n)
    (ha : armArgInScr scr tmp (if isSwap then .imm cb else .imm ca) = some (ca', ra, scr'))
    (hc_eq : c = ca' ++ [match op with
      | 0 => armIselInsI (.CSEL (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
      | 1 => armIselInsI (.CSINC (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
      | _ => armIselInsI (.CSINV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (xzr (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)])
    (hsce : scrOut = scr') :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      ScrOk armMach armScratch scrOut s' ∧
      ((∃ rx : XReg, (PArg.imm ca : PArg Reg Empty ArmCond (.bits n)) = PArg.gpr (.reg rx)) →
        s'.regs.getXReg .X16 = s.regs.getXReg .X16))
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  subst hc_eq hsce
  rw [emitClean_append]
  have hpa1 : armMach.PArgHolds s (.bits n) (if isSwap then .imm cb else .imm ca)
      (if isSwap then vb else va) := by
    cases isSwap; exact hca; exact hcb
  refine armWp_append (armArgInScr_wp hn64 htmp ha hpa1 hscr) ?_
  rintro s₁ ⟨hra₁, _, _, hdmem₁, hst₁, hfr₁, hscr₁, _⟩
  have hfrScr : armMach.Frame armCondReads s s₁ armScratch [] maskNone :=
    hfr₁.weaken (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact htmp)
      (fun v => v.elim) rfl
  simp only [emitClean_cons, emitClean_nil]
  have hcnd : (if isSwap then armNegCond cond else cond).interp s₁.status =
      if isSwap then !vc else vc := by
    rw [hst₁]; cases isSwap <;> simp [armNegCond_interp, hpc]
  have hrxw : (s₁.regs.getRegOrZr (.low (.reg ra) (armWidthOf n))).setWidth n =
      if isSwap then vb else va := by
    have h' : s₁.regs.getRegOrZr (.low (.reg ra) (armWidthOf n)) =
        (s₁.regs.getXReg ra).toBitVec.setWidth (armWidthOf n).bits := by
      cases armWidthOf n <;>
        (simp only [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, BitVec.take];
         apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
    rw [h', BitVec.setWidth_setWidth_of_le _ hnw, hra₁]
  have hrx32 : s₁.regs.getRegOrZr (.low (.reg ra) .W32) =
      (s₁.regs.getXReg ra).toBitVec.setWidth 32 := by
    simp only [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, BitVec.take]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rcases op with _ | _ | op
  · refine armWp_mono (armWrDstScr_wp hn64 hd (armSelectDir_wp 0 (armWidthOf n) d (.reg ra) .XZR
        (if isSwap then armNegCond cond else cond) s₁) hdmem₁ hfrScr hscr₁ ?_ ?_)
      fun s' ⟨hg, hm, hf, hsc, _⟩ => ⟨hg, hm, hf, hsc, fun ⟨_, h⟩ => by cases h⟩
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd, getRegOrZr_low_xzr]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at himm hrxw ⊢
      all_goals first
        | rw [hrxw]
        | (rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> rw [himm] <;>
           simp only [armWidthOf, RegWidth.bits, MemWidth.bits] <;> try decide)
    · intro hn32; subst hn32
      rw [show armWidthOf 32 = .W32 from rfl, hcnd, hrx32, getRegOrZr_low_xzr]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at himm hra₁ ⊢ <;>
        first | rw [hra₁] | (rw [himm]; try decide)
  · refine armWp_mono (armWrDstScr_wp hn64 hd (armSelectDir_wp 1 (armWidthOf n) d (.reg ra) .XZR
        (if isSwap then armNegCond cond else cond) s₁) hdmem₁ hfrScr hscr₁ ?_ ?_)
      fun s' ⟨hg, hm, hf, hsc, _⟩ => ⟨hg, hm, hf, hsc, fun ⟨_, h⟩ => by cases h⟩
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd, getRegOrZr_low_xzr]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at himm hrxw ⊢
      all_goals first
        | rw [hrxw]
        | (rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> rw [himm] <;>
           simp only [armWidthOf, RegWidth.bits, MemWidth.bits] <;> try decide)
    · intro hn32; subst hn32
      rw [show armWidthOf 32 = .W32 from rfl, hcnd, hrx32, getRegOrZr_low_xzr]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at himm hra₁ ⊢ <;>
        first | rw [hra₁] | (rw [himm]; try decide)
  · refine armWp_mono (armWrDstScr_wp hn64 hd (armSelectDir_wp (op + 2) (armWidthOf n) d (.reg ra)
        .XZR (if isSwap then armNegCond cond else cond) s₁) hdmem₁ hfrScr hscr₁ ?_ ?_)
      fun s' ⟨hg, hm, hf, hsc, _⟩ => ⟨hg, hm, hf, hsc, fun ⟨_, h⟩ => by cases h⟩
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd, getRegOrZr_low_xzr]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at himm hrxw ⊢
      all_goals first
        | rw [hrxw]
        | (rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> rw [himm] <;>
           simp only [armWidthOf, RegWidth.bits, MemWidth.bits] <;> try decide)
    · intro hn32; subst hn32
      rw [show armWidthOf 32 = .W32 from rfl, hcnd, hrx32, getRegOrZr_low_xzr]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at himm hra₁ ⊢ <;>
        first | rw [hra₁] | (rw [himm]; try decide)

private theorem armSelectCondScr_fastImmPair_wp [Host] {scr : List (Reg × BitVec 64)}
    {n : Nat} (hn : n ∈ [8, 16, 32, 64]) (cond : ArmCond) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData} (ca cb : BitVec n)
    (hd : XRegOrSp.reg d ∉ armScratch) (hpc : cond.interp s.status = vc)
    (hscr : ScrOk armMach armScratch scr s) (hca : ca = va) (hcb : cb = vb)
    (op : Nat) (isSwap : Bool) (tmp : XReg) (htmp : XRegOrSp.reg tmp ∈ armScratch)
    {ca' : List Instr} {ra : XReg} {scr' : List (Reg × BitVec 64)}
    (hrel : (if isSwap then va else vb) = match op with
      | 1 => (if isSwap then vb else va) + 1#n
      | 2 => ~~~(if isSwap then vb else va)
      | _ => -(if isSwap then vb else va))
    (ha : armArgInScr scr tmp (if isSwap then .imm cb else .imm ca) = some (ca', ra, scr'))
    (hc_eq : c = ca' ++ [match op with
      | 1 => armIselInsI (.CSINC (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (zr ra (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
      | 2 => armIselInsI (.CSINV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (zr ra (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)
      | _ => armIselInsI (.CSNEG (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (zr ra (armWidthOf n)) (if isSwap then armNegCond cond else cond).toKraken)])
    (hsce : scrOut = scr') :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      ScrOk armMach armScratch scrOut s' ∧
      ((∃ rx : XReg, (PArg.imm ca : PArg Reg Empty ArmCond (.bits n)) = PArg.gpr (.reg rx)) →
        s'.regs.getXReg .X16 = s.regs.getXReg .X16))
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  subst hc_eq hsce; rw [emitClean_append]
  have hpa1 : armMach.PArgHolds s (.bits n) (if isSwap then .imm cb else .imm ca)
      (if isSwap then vb else va) := by
    cases isSwap; exact hca; exact hcb
  refine armWp_append (armArgInScr_wp hn64 htmp ha hpa1 hscr) ?_
  rintro s₁ ⟨hra₁, _, _, hdmem₁, hst₁, hfr₁, hscr₁, _⟩
  have hfrScr : armMach.Frame armCondReads s s₁ armScratch [] maskNone :=
    hfr₁.weaken (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact htmp)
      (fun v => v.elim) rfl
  simp only [emitClean_cons, emitClean_nil]
  have hcnd : (if isSwap then armNegCond cond else cond).interp s₁.status =
      if isSwap then !vc else vc := by
    rw [hst₁]; cases isSwap <;> simp [armNegCond_interp, hpc]
  have hrxw : (s₁.regs.getRegOrZr (.low (.reg ra) (armWidthOf n))).setWidth n =
      if isSwap then vb else va := by
    have h' : s₁.regs.getRegOrZr (.low (.reg ra) (armWidthOf n)) =
        (s₁.regs.getXReg ra).toBitVec.setWidth (armWidthOf n).bits := by
      cases armWidthOf n <;>
        (simp only [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, BitVec.take];
         apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
    rw [h', BitVec.setWidth_setWidth_of_le _ hnw, hra₁]
  have hrx32 : s₁.regs.getRegOrZr (.low (.reg ra) .W32) =
      (s₁.regs.getXReg ra).toBitVec.setWidth 32 := by
    simp only [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, BitVec.take]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have h1w : (1#(armWidthOf n).bits).setWidth n = 1#n := by
    rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> decide
  have setW_add : ∀ {m k : Nat} (hle : k ≤ m) (x y : BitVec m),
      (x + y).setWidth k = x.setWidth k + y.setWidth k := by
    intro m k hle x y; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
    rw [Nat.mod_mod_of_dvd (x.toNat + y.toNat) (Nat.pow_dvd_pow 2 hle), Nat.add_mod]
  have setW_not : ∀ {m k : Nat} (hle : k ≤ m) (x : BitVec m),
      (~~~x).setWidth k = ~~~(x.setWidth k) := by
    intro m k hle x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, Nat.lt_of_lt_of_le hi hle]
  have setW_neg : ∀ {m k : Nat} (hle : k ≤ m) (x : BitVec m),
      (-x).setWidth k = -(x.setWidth k) := by
    intro m k hle x
    have h : (-x).setWidth k + x.setWidth k = 0#k := by
      rw [← setW_add hle (-x) x, BitVec.add_comm (-x) x, ← BitVec.sub_eq_add_neg,
        BitVec.sub_self, BitVec.setWidth_zero]
    calc (-x).setWidth k = (-x).setWidth k + x.setWidth k - x.setWidth k := by
          rw [BitVec.add_sub_cancel]
      _ = 0#k - x.setWidth k := by rw [h]
      _ = -(x.setWidth k) := by rw [← BitVec.zero_sub]
  rcases op with _ | _ | _ | op
  · refine armWp_mono (armWrDstScr_wp hn64 hd (armCsnegDir_wp (armWidthOf n) d (.reg ra) (.reg ra)
        (if isSwap then armNegCond cond else cond) s₁) hdmem₁ hfrScr hscr₁ ?_ ?_)
      fun s' ⟨hg, hm, hf, hsc, _⟩ => ⟨hg, hm, hf, hsc, fun ⟨_, h⟩ => by cases h⟩
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hrel hrxw ⊢
      all_goals first
        | (rw [hrxw]; done)
        | (rw [setW_neg hnw, hrxw, ← hrel]; done)
    · intro hn32; subst hn32
      rw [show armWidthOf 32 = .W32 from rfl, hcnd, hrx32]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true,
          Bool.not_false, MemWidth.bits] at hrel hra₁ ⊢
      all_goals first
        | (rw [hra₁]; done)
        | (rw [hra₁, ← hrel]; done)
        | (rw [setW_neg (by decide : 32 ≤ 32), BitVec.setWidth_eq, hra₁, ← hrel]; done)
  · refine armWp_mono (armWrDstScr_wp hn64 hd (armSelectDir_wp 1 (armWidthOf n) d (.reg ra)
        (.reg ra) (if isSwap then armNegCond cond else cond) s₁) hdmem₁ hfrScr hscr₁ ?_ ?_)
      fun s' ⟨hg, hm, hf, hsc, _⟩ => ⟨hg, hm, hf, hsc, fun ⟨_, h⟩ => by cases h⟩
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hrel hrxw ⊢
      all_goals first
        | (rw [hrxw]; done)
        | (rw [setW_add hnw, hrxw, h1w, ← hrel]; done)
    · intro hn32; subst hn32
      rw [show armWidthOf 32 = .W32 from rfl, hcnd, hrx32]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true,
          Bool.not_false, RegWidth.bits, MemWidth.bits] at hrel hra₁ ⊢
      all_goals first | (rw [hra₁]; done) | (rw [hra₁, ← hrel]; done)
  · refine armWp_mono (armWrDstScr_wp hn64 hd (armSelectDir_wp 2 (armWidthOf n) d (.reg ra)
        (.reg ra) (if isSwap then armNegCond cond else cond) s₁) hdmem₁ hfrScr hscr₁ ?_ ?_)
      fun s' ⟨hg, hm, hf, hsc, _⟩ => ⟨hg, hm, hf, hsc, fun ⟨_, h⟩ => by cases h⟩
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hrel hrxw ⊢
      all_goals first
        | (rw [hrxw]; done)
        | (rw [setW_not hnw, hrxw, ← hrel]; done)
    · intro hn32; subst hn32
      rw [show armWidthOf 32 = .W32 from rfl, hcnd, hrx32]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true,
          Bool.not_false, MemWidth.bits] at hrel hra₁ ⊢
      all_goals first | (rw [hra₁]; done) | (rw [hra₁, ← hrel]; done)
  · refine armWp_mono (armWrDstScr_wp hn64 hd (armCsnegDir_wp (armWidthOf n) d (.reg ra) (.reg ra)
        (if isSwap then armNegCond cond else cond) s₁) hdmem₁ hfrScr hscr₁ ?_ ?_)
      fun s' ⟨hg, hm, hf, hsc, _⟩ => ⟨hg, hm, hf, hsc, fun ⟨_, h⟩ => by cases h⟩
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hrel hrxw ⊢
      all_goals first
        | (rw [hrxw]; done)
        | (rw [setW_neg hnw, hrxw, ← hrel]; done)
    · intro hn32; subst hn32
      rw [show armWidthOf 32 = .W32 from rfl, hcnd, hrx32]
      cases isSwap <;> cases vc <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true,
          Bool.not_false, MemWidth.bits] at hrel hra₁ ⊢
      all_goals first
        | (rw [hra₁]; done)
        | (rw [hra₁, ← hrel]; done)
        | (rw [setW_neg (by decide : 32 ≤ 32), BitVec.setWidth_eq, hra₁, ← hrel]; done)

theorem armSelectCondScr_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (cond : ArmCond)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hc : armSelectCondScrIns scr n cond pa pb d = some (c, scrOut))
    (hd : XRegOrSp.reg d ∉ armScratch) (hpc : cond.interp s.status = vc)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      ScrOk armMach armScratch scrOut s' ∧
      ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16))
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have hd16 : .X16 ≠ d := (xreg_ne_scratch_of_not_mem hd).1.symm
  have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
  have wrDstScr := @armWrDstScr_wp _ n hn64 d hd
  have fallback : (do
        let (ca, ra, scr1) ← armArgInScr scr .X16 pa
        let (cb, rb, scr2) ← armArgInScr scr1 .X17 pb
        some (ca ++ cb ++ [armIselInsI (.CSEL (zr d (armWidthOf n)) (zr ra (armWidthOf n))
          (zr rb (armWidthOf n)) cond.toKraken)], scr2)) = some (c, scrOut) →
      _root_.Program.wp (emitClean c) (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
        ScrOk armMach armScratch scrOut s' ∧
        ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16))
        (fun _ _ => False) s := by
    intro hfb
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hfb
    rcases hfb with ⟨⟨ca, ra, scr1⟩, ha, ⟨cb, rb, scr2⟩, hb, rfl, rfl⟩
    rw [emitClean_append, emitClean_cons, emitClean_nil]
    refine armWp_append (armArgs2Scr_wp hn64 hn64 ha hb hpa hpb hga hgb hscr) ?_
    rintro s₂ ⟨hra, hrb, _, _, hd₂, hst₂, hfr₂, hscr₂, hx16_2⟩
    refine armWp_mono
      (wrDstScr (armCselDir_wp (armWidthOf n) d ra rb cond.toKraken s₂) hd₂ hfr₂ hscr₂ ?_ ?_)
      fun s' ⟨hg, hm, hf, hsc, hx16'⟩ => ⟨hg, hm, hf, hsc, fun h => hx16'.trans (hx16_2 h)⟩
    · rw [show cond.toKraken.interp s₂.status = vc from hst₂ ▸ hpc]
      cases vc <;> simp only [↓reduceIte, Bool.false_eq_true, BitVec.setWidth_setWidth_of_le _ hn64]
      · rw [BitVec.setWidth_setWidth_of_le _ hnw, hrb]
      · rw [BitVec.setWidth_setWidth_of_le _ hnw, hra]
    · intro hn32; subst hn32
      rw [show cond.toKraken.interp s₂.status = vc from hst₂ ▸ hpc,
        show (armWidthOf 32).bits = 32 from rfl]
      cases vc <;> simp only [↓reduceIte, Bool.false_eq_true]
      · rw [hrb]
      · rw [hra]
  have fastRegImm : ∀ (op : Nat) (isSwap : Bool) (rx : XReg) {vr : BitVec n}
      (hrx : (s.regs.getXReg rx).toBitVec.setWidth n = vr)
      (himm : (if isSwap then va else vb) = match op with
        | 0 => 0#n | 1 => 1#n | _ => ~~~0#n)
      (hreg : (if isSwap then vb else va) = vr)
      (hc_eq : c = [match op with
        | 0 => armIselInsI (.CSEL (zr d (armWidthOf n)) (zr rx (armWidthOf n)) (xzr (armWidthOf n))
            (if isSwap then armNegCond cond else cond).toKraken)
        | 1 => armIselInsI (.CSINC (zr d (armWidthOf n)) (zr rx (armWidthOf n)) (xzr (armWidthOf n))
            (if isSwap then armNegCond cond else cond).toKraken)
        | _ => armIselInsI (.CSINV (zr d (armWidthOf n)) (zr rx (armWidthOf n)) (xzr (armWidthOf n))
            (if isSwap then armNegCond cond else cond).toKraken)])
      (hsce : scrOut = scr),
      _root_.Program.wp (emitClean c) (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
        ScrOk armMach armScratch scrOut s' ∧
        ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16))
        (fun _ _ => False) s := by
    intro op isSwap rx vr hrx himm hreg hceq hsce; subst hceq hsce
    simp only [emitClean_cons, emitClean_nil]
    have hcnd : (if isSwap then armNegCond cond else cond).interp s.status =
        if isSwap then !vc else vc := by
      cases isSwap <;> simp [armNegCond_interp, hpc]
    have hrxw : (s.regs.getRegOrZr (.low (.reg rx) (armWidthOf n))).setWidth n = vr := by
      have h' : s.regs.getRegOrZr (.low (.reg rx) (armWidthOf n)) =
          (s.regs.getXReg rx).toBitVec.setWidth (armWidthOf n).bits := by
        cases armWidthOf n <;>
          (simp only [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, BitVec.take];
           apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
      rw [h', BitVec.setWidth_setWidth_of_le _ hnw, hrx]
    have hrx32 :
        s.regs.getRegOrZr (.low (.reg rx) .W32) = (s.regs.getXReg rx).toBitVec.setWidth 32 := by
      simp only [Reg64s.getRegOrZr, Reg64s.getRegOrZr64, RegOrZr.base, BitVec.take]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rcases op with _ | _ | op
    · refine armWp_mono (wrDstScr (armSelectDir_wp 0 (armWidthOf n) d (.reg rx) .XZR
          (if isSwap then armNegCond cond else cond) s) rfl hfr0 hscr ?_ ?_)
        fun s' ⟨hg, hm, hf, hsc, hx⟩ => ⟨hg, hm, hf, hsc, fun _ => hx⟩
      · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd, getRegOrZr_low_xzr]
        cases isSwap <;> cases vc <;>
          simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at himm hreg ⊢
        all_goals first
          | rw [hrxw, hreg]
          | (rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> rw [himm] <;>
             simp only [armWidthOf, RegWidth.bits, MemWidth.bits] <;> try decide)
      · intro hn32; subst hn32
        rw [show armWidthOf 32 = .W32 from rfl, hcnd, hrx32, getRegOrZr_low_xzr]
        cases isSwap <;> cases vc <;>
          simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true,
            Bool.not_false] at himm hreg ⊢ <;>
          first | rw [hrx, hreg] | (rw [himm]; try decide)
    · refine armWp_mono (wrDstScr (armSelectDir_wp 1 (armWidthOf n) d (.reg rx) .XZR
          (if isSwap then armNegCond cond else cond) s) rfl hfr0 hscr ?_ ?_)
        fun s' ⟨hg, hm, hf, hsc, hx⟩ => ⟨hg, hm, hf, hsc, fun _ => hx⟩
      · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd, getRegOrZr_low_xzr]
        cases isSwap <;> cases vc <;>
          simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at himm hreg ⊢
        all_goals first
          | rw [hrxw, hreg]
          | (rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> rw [himm] <;>
             simp only [armWidthOf, RegWidth.bits, MemWidth.bits] <;> try decide)
      · intro hn32; subst hn32
        rw [show armWidthOf 32 = .W32 from rfl, hcnd, hrx32, getRegOrZr_low_xzr]
        cases isSwap <;> cases vc <;>
          simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true,
            Bool.not_false] at himm hreg ⊢ <;>
          first | rw [hrx, hreg] | (rw [himm]; try decide)
    · refine armWp_mono (wrDstScr (armSelectDir_wp (op + 2) (armWidthOf n) d (.reg rx) .XZR
          (if isSwap then armNegCond cond else cond) s) rfl hfr0 hscr ?_ ?_)
        fun s' ⟨hg, hm, hf, hsc, hx⟩ => ⟨hg, hm, hf, hsc, fun _ => hx⟩
      · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd, getRegOrZr_low_xzr]
        cases isSwap <;> cases vc <;>
          simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] at himm hreg ⊢
        all_goals first
          | rw [hrxw, hreg]
          | (rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> rw [himm] <;>
             simp only [armWidthOf, RegWidth.bits, MemWidth.bits] <;> try decide)
      · intro hn32; subst hn32
        rw [show armWidthOf 32 = .W32 from rfl, hcnd, hrx32, getRegOrZr_low_xzr]
        cases isSwap <;> cases vc <;>
          simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true,
            Bool.not_false] at himm hreg ⊢ <;>
          first | rw [hrx, hreg] | (rw [himm]; try decide)
  cases pa with
  | vec vr => exact vr.elim
  | imm ca => cases pb with
    | vec vr => exact vr.elim
    | gpr r => cases r with
      | SP => dsimp only [armSelectCondScrIns] at hc; simp [armArgInScr] at hc
      | reg rb =>
        have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
        have hca : ca = va := hpa
        dsimp only [armSelectCondScrIns] at hc
        by_cases hc0 : ca == 0#n
        · simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          exact fastRegImm 0 true rb hrb (hca.symm.trans (beq_iff_eq.mp hc0)) rfl hc.1.symm
            hc.2.symm
        · by_cases hc1 : ca == 1#n
          · simp only [hc0, hc1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at hc
            exact fastRegImm 1 true rb hrb (hca.symm.trans (beq_iff_eq.mp hc1)) rfl hc.1.symm
              hc.2.symm
          · by_cases hcn1 : ca == ~~~0#n
            · simp only [hc0, hc1, hcn1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hc
              exact fastRegImm 2 true rb hrb (hca.symm.trans (beq_iff_eq.mp hcn1)) rfl hc.1.symm
                hc.2.symm
            · simp only [hc0, hc1, hcn1, Bool.false_eq_true, ↓reduceIte, bind,
                Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨⟨ca', ra', scr'⟩, ha, rfl, rfl⟩
              exact fallback (by rw [ha]; dsimp only [armArgInScr]; simp)
    | imm cb =>
      have hca : ca = va := hpa; have hcb : cb = vb := hpb
      dsimp only [armSelectCondScrIns] at hc
      by_cases heq : ca == cb
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        have hcae : ca = vb := (beq_iff_eq.mp heq).trans hcb
        have hv : va = vb := hca.symm.trans hcae
        rw [hcae]
        refine armWp_mono (wrDstScr (armMovImm_wp d (vb.setWidth 64) s) rfl hfr0 hscr ?_ ?_)
          fun s' ⟨hg, hm, hf, hsc, hx⟩ => ⟨hg, hm, hf, hsc, fun _ => hx⟩
        · rw [hv, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]; cases vc <;> rfl
        · intro hn32; subst hn32; rw [hv]; cases vc <;> rfl
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hc
        have fastImmImm : ∀ (isInv flip : Bool),
            (va = if isInv then (if flip then ~~~0#n else 0#n) else (if flip then 1#n else 0#n)) →
            (vb = if isInv then (if flip then 0#n else ~~~0#n) else (if flip then 0#n else 1#n)) →
            c = [if isInv then
                armIselInsI (.CSINV (zr d (armWidthOf n)) (xzr (armWidthOf n)) (xzr (armWidthOf n))
                  (if flip then armNegCond cond else cond).toKraken)
              else
                armIselInsI (.CSINC (zr d (armWidthOf n)) (xzr (armWidthOf n)) (xzr (armWidthOf n))
                  (if flip then armNegCond cond else cond).toKraken)] →
            scrOut = scr →
            _root_.Program.wp (emitClean c) (fun s' =>
              GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
              armMach.mem s' = armMach.mem s ∧
              armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
              ScrOk armMach armScratch scrOut s' ∧
              ((∃ rx : XReg,
                  (PArg.imm ca : PArg Reg Empty ArmCond (.bits n)) = PArg.gpr (.reg rx)) →
                s'.regs.getXReg .X16 = s.regs.getXReg .X16))
              (fun _ _ => False) s := by
          intro isInv flip hva hvb hceq hsce; subst hceq hsce
          simp only [emitClean_cons, emitClean_nil]
          have hcnd : (if flip then armNegCond cond else cond).interp s.status =
              if flip then !vc else vc := by
            cases flip <;> simp [armNegCond_interp, hpc]
          cases isInv
          · refine armWp_mono (wrDstScr (armSelectDir_wp 1 (armWidthOf n) d .XZR .XZR
                (if flip then armNegCond cond else cond) s) rfl hfr0 hscr ?_ ?_)
              fun s' ⟨hg, hm, hf, hsc, _⟩ => ⟨hg, hm, hf, hsc, fun ⟨_, h⟩ => nomatch h⟩
            · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd, getRegOrZr_low_xzr]
              rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;>
                cases flip <;> cases vc <;>
                simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
                  armWidthOf, RegWidth.bits, MemWidth.bits] <;>
                first | (rw [hva]; decide) | (rw [hvb]; decide)
            · intro hn32; subst hn32
              rw [show armWidthOf 32 = .W32 from rfl, hcnd, getRegOrZr_low_xzr]
              cases flip <;> cases vc <;>
                simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
                  RegWidth.bits, MemWidth.bits] <;>
                first | (rw [hva]; decide) | (rw [hvb]; decide)
          · refine armWp_mono (wrDstScr (armSelectDir_wp 2 (armWidthOf n) d .XZR .XZR
                (if flip then armNegCond cond else cond) s) rfl hfr0 hscr ?_ ?_)
              fun s' ⟨hg, hm, hf, hsc, _⟩ => ⟨hg, hm, hf, hsc, fun ⟨_, h⟩ => nomatch h⟩
            · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd, getRegOrZr_low_xzr]
              rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;>
                cases flip <;> cases vc <;>
                simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
                  armWidthOf, RegWidth.bits, MemWidth.bits] <;>
                first | (rw [hva]; decide) | (rw [hvb]; decide)
            · intro hn32; subst hn32
              rw [show armWidthOf 32 = .W32 from rfl, hcnd, getRegOrZr_low_xzr]
              cases flip <;> cases vc <;>
                simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
                  RegWidth.bits, MemWidth.bits] <;>
                first | (rw [hva]; decide) | (rw [hvb]; decide)
        by_cases h10 : (ca == 1#n && cb == 0#n) = true
        · simp only [h10, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          simp only [Bool.and_eq_true, beq_iff_eq] at h10
          exact fastImmImm false true (hca.symm.trans h10.1) (hcb.symm.trans h10.2)
            hc.1.symm hc.2.symm
        · simp only [h10, Bool.false_eq_true, ↓reduceIte] at hc
          by_cases h01 : (ca == 0#n && cb == 1#n) = true
          · simp only [h01, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            simp only [Bool.and_eq_true, beq_iff_eq] at h01
            exact fastImmImm false false (hca.symm.trans h01.1) (hcb.symm.trans h01.2)
              hc.1.symm hc.2.symm
          · simp only [h01, Bool.false_eq_true, ↓reduceIte] at hc
            by_cases hn10 : (ca == ~~~0#n && cb == 0#n) = true
            · simp only [hn10, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
              simp only [Bool.and_eq_true, beq_iff_eq] at hn10
              exact fastImmImm true true (hca.symm.trans hn10.1) (hcb.symm.trans hn10.2)
                hc.1.symm hc.2.symm
            · simp only [hn10, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases h0n1 : (ca == 0#n && cb == ~~~0#n) = true
              · simp only [h0n1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
                simp only [Bool.and_eq_true, beq_iff_eq] at h0n1
                exact fastImmImm true false (hca.symm.trans h0n1.1) (hcb.symm.trans h0n1.2)
                  hc.1.symm hc.2.symm
              · simp only [h0n1, Bool.false_eq_true, ↓reduceIte] at hc
                have fastImmOne := @armSelectCondScr_fastImmOne_wp _ scr n hn cond d vc va vb c
                  scrOut s ca cb hd hpc hscr hca hcb
                have fastImmPair := @armSelectCondScr_fastImmPair_wp _ scr n hn cond d vc va vb c
                  scrOut s ca cb hd hpc hscr hca hcb
                by_cases hneg : (ca == -cb) = true
                · simp only [hneg, ↓reduceIte] at hc
                  have hneg' : va = -vb :=
                    hca.symm.trans ((beq_iff_eq.mp hneg).trans (congrArg _ hcb))
                  by_cases hle : Nat.ble cb.toNat ca.toNat = true
                  · simp only [hle, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq,
                      Prod.mk.injEq] at hc
                    rcases hc with ⟨⟨cb', rb, scr'⟩, hb, rfl, rfl⟩
                    exact fastImmPair 0 true .X17 x17_mem_scratch hneg' hb rfl rfl
                  · have hlef : Nat.ble cb.toNat ca.toNat = false := Bool.eq_false_iff.mpr hle
                    simp only [hlef, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff,
                      Option.some.injEq, Prod.mk.injEq] at hc
                    rcases hc with ⟨⟨ca', ra, scr'⟩, ha, rfl, rfl⟩
                    have hneg2 : vb = -va := by rw [hneg', BitVec.neg_neg]
                    exact fastImmPair 0 false .X16 x16_mem_scratch hneg2 ha rfl rfl
                · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hc
                  by_cases hcb0 : (cb == 0#n) = true
                  · simp only [hcb0, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq,
                      Prod.mk.injEq] at hc
                    rcases hc with ⟨⟨ca', ra, scr'⟩, ha, rfl, rfl⟩
                    exact fastImmOne 0 false .X16 x16_mem_scratch
                      (hcb.symm.trans (beq_iff_eq.mp hcb0)) ha rfl rfl
                  · simp only [hcb0, Bool.false_eq_true, ↓reduceIte] at hc
                    by_cases hcb1 : (cb == 1#n) = true
                    · simp only [hcb1, ↓reduceIte, bind, Option.bind_eq_some_iff, Option.some.injEq,
                        Prod.mk.injEq] at hc
                      rcases hc with ⟨⟨ca', ra, scr'⟩, ha, rfl, rfl⟩
                      exact fastImmOne 1 false .X16 x16_mem_scratch
                        (hcb.symm.trans (beq_iff_eq.mp hcb1)) ha rfl rfl
                    · simp only [hcb1, Bool.false_eq_true, ↓reduceIte] at hc
                      by_cases hcbn1 : (cb == ~~~0#n) = true
                      · simp only [hcbn1, ↓reduceIte, bind, Option.bind_eq_some_iff,
                          Option.some.injEq, Prod.mk.injEq] at hc
                        rcases hc with ⟨⟨ca', ra, scr'⟩, ha, rfl, rfl⟩
                        exact fastImmOne 2 false .X16 x16_mem_scratch
                          (hcb.symm.trans (beq_iff_eq.mp hcbn1)) ha rfl rfl
                      · simp only [hcbn1, Bool.false_eq_true, ↓reduceIte] at hc
                        by_cases hca0 : (ca == 0#n) = true
                        · simp only [hca0, ↓reduceIte, bind, Option.bind_eq_some_iff,
                            Option.some.injEq, Prod.mk.injEq] at hc
                          rcases hc with ⟨⟨cb', rb, scr'⟩, hb, rfl, rfl⟩
                          exact fastImmOne 0 true .X17 x17_mem_scratch
                            (hca.symm.trans (beq_iff_eq.mp hca0)) hb rfl rfl
                        · simp only [hca0, Bool.false_eq_true, ↓reduceIte] at hc
                          by_cases hca1 : (ca == 1#n) = true
                          · simp only [hca1, ↓reduceIte, bind, Option.bind_eq_some_iff,
                              Option.some.injEq, Prod.mk.injEq] at hc
                            rcases hc with ⟨⟨cb', rb, scr'⟩, hb, rfl, rfl⟩
                            exact fastImmOne 1 true .X17 x17_mem_scratch
                              (hca.symm.trans (beq_iff_eq.mp hca1)) hb rfl rfl
                          · simp only [hca1, Bool.false_eq_true, ↓reduceIte] at hc
                            by_cases hcan1 : (ca == ~~~0#n) = true
                            · simp only [hcan1, ↓reduceIte, bind, Option.bind_eq_some_iff,
                                Option.some.injEq, Prod.mk.injEq] at hc
                              rcases hc with ⟨⟨cb', rb, scr'⟩, hb, rfl, rfl⟩
                              exact fastImmOne 2 true .X17 x17_mem_scratch
                                (hca.symm.trans (beq_iff_eq.mp hcan1)) hb rfl rfl
                            · simp only [hcan1, Bool.false_eq_true, ↓reduceIte] at hc
                              by_cases hinc1 : (cb == ca + 1#n) = true
                              · simp only [hinc1, ↓reduceIte, bind, Option.bind_eq_some_iff,
                                  Option.some.injEq, Prod.mk.injEq] at hc
                                rcases hc with ⟨⟨ca', ra, scr'⟩, ha, rfl, rfl⟩
                                exact fastImmPair 1 false .X16 x16_mem_scratch
                                  (by simp [hcb.symm, hca.symm, beq_iff_eq.mp hinc1])
                                  ha rfl rfl
                              · simp only [hinc1, Bool.false_eq_true, ↓reduceIte] at hc
                                by_cases hinc2 : (ca == cb + 1#n) = true
                                · simp only [hinc2, ↓reduceIte, bind, Option.bind_eq_some_iff,
                                    Option.some.injEq, Prod.mk.injEq] at hc
                                  rcases hc with ⟨⟨cb', rb, scr'⟩, hb, rfl, rfl⟩
                                  exact fastImmPair 1 true .X17 x17_mem_scratch
                                    (by simp [hca.symm, hcb.symm, beq_iff_eq.mp hinc2])
                                    hb rfl rfl
                                · simp only [hinc2, Bool.false_eq_true, ↓reduceIte] at hc
                                  by_cases hnot : (cb == ~~~ca) = true
                                  · simp only [hnot, ↓reduceIte] at hc
                                    have hnot1 : vb = ~~~va :=
                                      hcb.symm.trans ((beq_iff_eq.mp hnot).trans (congrArg _ hca))
                                    by_cases hle : Nat.ble cb.toNat ca.toNat = true
                                    · simp only [hle, ↓reduceIte, bind, Option.bind_eq_some_iff,
                                        Option.some.injEq, Prod.mk.injEq] at hc
                                      rcases hc with ⟨⟨cb', rb, scr'⟩, hb, rfl, rfl⟩
                                      exact fastImmPair 2 true .X17 x17_mem_scratch
                                        (by simp [hnot1, BitVec.not_not]) hb rfl rfl
                                    · have hlef : Nat.ble cb.toNat ca.toNat = false :=
                                        Bool.eq_false_iff.mpr hle
                                      simp only [hlef, Bool.false_eq_true, ↓reduceIte, bind,
                                        Option.bind_eq_some_iff, Option.some.injEq,
                                        Prod.mk.injEq] at hc
                                      rcases hc with ⟨⟨ca', ra, scr'⟩, ha, rfl, rfl⟩
                                      exact fastImmPair 2 false .X16 x16_mem_scratch
                                        hnot1 ha rfl rfl
                                  · simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hc
                                    exact fallback hc
  | gpr r => cases r with
    | SP =>
      dsimp only [armSelectCondScrIns] at hc
      cases pb <;> simp [armArgInScr] at hc
    | reg ra =>
      have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
      cases pb with
      | vec vr => exact vr.elim
      | gpr _ => dsimp only [armSelectCondScrIns] at hc; exact fallback hc
      | imm cb =>
        have hcb : cb = vb := hpb
        dsimp only [armSelectCondScrIns] at hc
        by_cases hc0 : cb == 0#n
        · simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          exact fastRegImm 0 false ra hra (hcb.symm.trans (beq_iff_eq.mp hc0)) rfl hc.1.symm
            hc.2.symm
        · by_cases hc1 : cb == 1#n
          · simp only [hc0, hc1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at hc
            exact fastRegImm 1 false ra hra (hcb.symm.trans (beq_iff_eq.mp hc1)) rfl hc.1.symm
              hc.2.symm
          · by_cases hcn1 : cb == ~~~0#n
            · simp only [hc0, hc1, hcn1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hc
              exact fastRegImm 2 false ra hra (hcb.symm.trans (beq_iff_eq.mp hcn1)) rfl hc.1.symm
                hc.2.symm
            · simp only [hc0, hc1, hcn1, Bool.false_eq_true, ↓reduceIte, bind,
                Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨⟨cb', rb', scr'⟩, hb, rfl, rfl⟩
              exact fallback (by
                have ha' :
                    armArgInScr scr .X16 (.gpr (.reg ra) : PArg Reg Empty ArmCond (.bits n)) =
                      some ([], ra, scr) := rfl
                rw [ha']; simp only [bind, Option.bind_some, hb]; rfl)

theorem armSelectOpScr_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (pc : PArg Reg Empty ArmCond .bool) (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (hc : armSelectOpScrIns scr n pc pa pb d = some (c, clob, scrOut))
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (_hgc : ∀ r ∈ pc.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (if vc then va else vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      ScrOk armMach armScratch scrOut s' ∧
      ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16))
      (fun _ _ => False) s := by
  dsimp only [armSelectOpScrIns] at hc; split at hc
  · simp at hc
  · rename_i hn; replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    have hnw := mem_armWidths_le_armWidth hn
    have hd16 : .X16 ≠ d := (xreg_ne_scratch_of_not_mem hd).1.symm
    have copyScr : ∀ {xpa : PArg Reg Empty ArmCond (.bits n)} {xv : BitVec n}
        {ci : List Instr} {cl : FlagMask},
        armCopyBitsIns n xpa d = some (ci, cl) → armMach.PArgHolds s (.bits n) xpa xv →
        _root_.Program.wp (emitClean ci) (fun s' =>
          GprHoldsZ (armMach.getGpr s' (.reg d)) n xv ∧ armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] cl ∧
          ScrOk armMach armScratch scr s' ∧
          ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16))
          (fun _ _ => False) s := by
      intro xpa xv ci cl hci hxp
      have finWr : ∀ {val64 : BitVec 64} {p : List Directive},
          _root_.Program.wp p (fun s' => s' = wr s d val64) (fun _ _ => False) s →
          val64.setWidth n = xv → (n = 32 → val64 = xv.setWidth 64) →
          _root_.Program.wp p (fun s' =>
            GprHoldsZ (armMach.getGpr s' (.reg d)) n xv ∧ armMach.mem s' = armMach.mem s ∧
            armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
            ScrOk armMach armScratch scr s' ∧
            ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16))
            (fun _ _ => False) s := by
        intro val64 p hwp hv hv32
        refine armWp_mono hwp ?_; rintro s' rfl
        refine ⟨⟨⟨hn64, by simpa [get_wr_same] using hv⟩, fun hn32 => by
            simpa [get_wr_same] using hv32 hn32⟩,
          rfl, frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hd,
          fun _ => Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16.symm⟩
      cases xpa with
      | vec vr => exact vr.elim
      | gpr r => cases r with | SP => simp [armCopyBitsIns] at hci | reg rx =>
        simp only [armCopyBitsIns, Option.some.injEq, Prod.mk.injEq] at hci
        rcases hci with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = xv := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hxp.2
        exact finWr (armMovRegDir_wp (armWidthOf n) d rx s)
          (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw,
            hrx])
          (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])
      | imm cv =>
        simp only [armCopyBitsIns, Option.some.injEq, Prod.mk.injEq] at hci
        rcases hci with ⟨rfl, rfl⟩; simp only [Machine.PArgHolds] at hxp; subst hxp
        exact finWr (armMovImm_wp d (cv.setWidth 64) s)
          (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
          (fun hn32 => by subst hn32; rfl)
    cases pc with
    | vec vr => exact vr.elim
    | imm bv =>
      simp only [Machine.PArgHolds] at hpc; subst hpc
      cases bv
      · dsimp only at hc; rw [Option.map_eq_some_iff] at hc
        rcases hc with ⟨⟨ci, cl'⟩, hci, hceq⟩; cases hceq
        exact copyScr hci hpb
      · dsimp only at hc; rw [Option.map_eq_some_iff] at hc
        rcases hc with ⟨⟨ci, cl'⟩, hci, hceq⟩; cases hceq
        exact copyScr hci hpa
    | flag cond =>
      dsimp only at hc; simp only [bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hc
      rcases hc with ⟨⟨sel, scr'⟩, hsel, rfl, rfl, rfl⟩
      exact armSelectCondScr_wp hn cond pa pb d hsel hd hpc hga hgb hscr hpa hpb
    | gpr r => cases r with | SP => simp at hc | reg rc =>
      dsimp only at hc; simp only [bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hc
      rcases hc with ⟨⟨sel, scr'⟩, hsel, rfl, rfl, rfl⟩
      have hrc : (s.regs.getXReg rc).toBitVec.setWidth 8 = BitVec.ofNat 8 vc.toNat := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hpc
      let st1 := StatusFlags.from_result
        ((s.regs.getXReg rc).toBitVec.setWidth 32 &&& 1#32) { c := false, v := false }
      rw [emitClean_cons]
      refine armWp_cons (armDirFallsTo_wp (Q := fun s' => s' = { s with status := st1 })
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_one, RegWidth.bits,
            MemWidth.bits]
          exact hk _ rfl) ?_
      rintro s₁ rfl
      have hpa₁ : armMach.PArgHolds { s with status := st1 } (.bits n) pa va := by
        cases pa with | vec vr => exact vr.elim | imm _ => exact hpa | gpr _ => exact hpa
      have hpb₁ : armMach.PArgHolds { s with status := st1 } (.bits n) pb vb := by
        cases pb with | vec vr => exact vr.elim | imm _ => exact hpb | gpr _ => exact hpb
      have hne1 : ArmCond.ne.interp st1 = vc := by
        have hmask : (s.regs.getXReg rc).toBitVec.setWidth 32 &&& 1#32 =
            if vc then 1#32 else 0#32 := by
          have hb0 := congrArg (fun z => z.getLsbD 0) hrc
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases hi0 : i = 0
          · subst hi0; simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth] at hb0 ⊢
            cases vc <;> simp_all <;> decide
          · have h0 : (1#32 : BitVec 32).getLsbD i = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
                (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ i)))
            cases vc <;> simp [BitVec.getLsbD_and, h0]
        change CondCode.NE.interp st1 = vc
        dsimp only [st1]; rw [hmask]; cases vc <;> decide
      have hscr₁ : ScrOk armMach armScratch scr { s with status := st1 } :=
        scrOk_of_keeps hscr fun r _ => by cases r <;> rfl
      refine armWp_mono (armSelectCondScr_wp hn .ne pa pb d hsel hd hne1 hga hgb hscr₁ hpa₁ hpb₁)
        ?_
      rintro s' ⟨hg, hdm, hfr, hscr', hx⟩
      exact ⟨hg, hdm, armFrame_nzcv fun r hr => hfr.1 r hr, hscr', hx⟩

end LeanQbe.T.Arm64
