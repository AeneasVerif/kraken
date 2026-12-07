module

public import LeanQbe.T.Arm64.Frame
public import LeanQbe.T.Arm64.IselPure
public import LeanQbe.T.AbiLemmas
import Kraken.AArch64.Parser
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.KStep
import LeanQbe.T.Arm64.IselStepRules

/-!
# AAPCS64 Arm64 Frame Verification
Proves `armFrameSpec : FrameTarget armMach armFrame armCondReads`, `NoLab`, and `ParserChecks`
up to `armFrameSize ns ≤ 2 ^ 64`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open Std Std.ExtHashMap
open scoped LeanQbe.T.FC

/-! ## 1. Frame size arithmetic, alignment, and address helpers -/

theorem armFrameSize_ge (ns : Nat) : 8 * ns + 8 ≤ armFrameSize ns := by
  dsimp only [armFrameSize]; omega
theorem armFrameSize_slots (ns : Nat) : 8 * ns ≤ armFrameSize ns := by
  have := armFrameSize_ge ns; omega
theorem armFrameSize_mod (ns : Nat) : armFrameSize ns % 16 = 0 := by
  dsimp only [armFrameSize]; omega

theorem armCheckSP_eq_false (s : MachineData) (hsp : (get s .SP).toNat % 16 = 0) :
    (s.regs.getRegOrSp RegOrSp.SP % 16#64 != 0#64) = false := by
  have h' : s.regs.SP.toBitVec % 16#64 = 0#64 := by
    rw [get_sp] at hsp; bv_omega
  simp [Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, BitVec.take, h']

@[t_step_simp]
theorem armAtSp_eval [Labels] (s : MachineData) (o : Nat) (p : Std.Rco Int64) :
    (atOff .SP o).eval s p = (s.regs.SP.toBitVec + BitVec.ofNat 64 o, s) := by
  simp only [AddrExpr.eval, ConstExpr.interp, Reg64s.getRegOrSp_sp64, BitVec.signed,
    BitVec.ofInt_add, BitVec.ofInt_toInt]
  rw [ofInt_toInt_ofNat]

@[t_step_simp]
theorem armAtSpIdx_eval [Labels] (s : MachineData) (r : XReg) (p : Std.Rco Int64) :
    (armAtSpIdx r).eval s p = (s.regs.SP.toBitVec + (s.regs.getXReg r).toBitVec, s) := by
  dsimp only [AddrExpr.eval, MemExtRegExpr.interp, BitVec.apply_mem_extend]
  simp only [Reg64s.getRegOrSp_sp64, BitVec.signed, Reg64s.getRegOrZr64, RegOrZr.base]
  exact congrArg (·, s) (ofInt_toInt_add_toNat _ _)

@[t_step_simp]
theorem armAtSpPre_eval [Labels] (s : MachineData) (n : Nat) (p : Std.Rco Int64) :
    (atSpPre n).eval s p =
      (s.regs.SP.toBitVec - BitVec.ofNat 64 n,
       { s with regs :=
         { s.regs with SP := UInt64.ofBitVec (s.regs.SP.toBitVec - BitVec.ofNat 64 n) } }) := by
  have h : BitVec.ofInt 64 (s.regs.SP.toBitVec.toInt + (-Int64.ofNat n).toInt) =
      s.regs.SP.toBitVec - BitVec.ofNat 64 n := by
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt, ← Int64.toInt_toBitVec, BitVec.ofInt_toInt,
      Int64.toBitVec_neg, ← BitVec.sub_eq_add_neg]; rfl
  simp only [AddrExpr.eval, ConstExpr.interp, Reg64s.getRegOrSp_sp64,
    Reg64s.setRegOrSp_sp64, BitVec.signed, h]

@[t_step_simp]
theorem armAtSpPost_eval [Labels] (s : MachineData) (n : Nat) (p : Std.Rco Int64) :
    (atSpPost n).eval s p =
      (s.regs.SP.toBitVec,
       { s with regs :=
         { s.regs with SP := UInt64.ofBitVec (s.regs.SP.toBitVec + BitVec.ofNat 64 n) } }) := by
  simp only [AddrExpr.eval, ConstExpr.interp, Reg64s.getRegOrSp_sp64,
    Reg64s.setRegOrSp_sp64, BitVec.signed, BitVec.ofInt_add, BitVec.ofInt_toInt,
    ofInt_toInt_ofNat]

/-! ## 2. Frame helpers & shared building-block `Program.wp` lemmas -/

private theorem armFrame_upd_regs2 {s s' : MachineData} {gClob : List Reg} {fClob : FlagMask}
    (hkeep : ∀ r, r ∉ gClob → get s' r = get s r)
    (hflg : fClob = maskAll ∨ s'.status = s.status) :
    armMach.Frame armCondReads s s' gClob [] fClob :=
  armFrame_upd_regs hkeep (hflg.elim Or.inl (fun h => Or.inr (Or.inr h)))

private theorem armKeep_regs {s s' : MachineData} (gClob : List Reg)
    (hsp : .SP ∉ gClob → s'.regs.SP = s.regs.SP)
    (hx : ∀ x : XReg, .reg x ∉ gClob → s'.regs.getXReg x = s.regs.getXReg x) :
    ∀ r, r ∉ gClob → get s' r = get s r := fun r hr => by
  cases r with | SP => simp [get_sp, hsp hr] | reg x => simp [get_reg, hx x hr]

private theorem armFrame_keep_scratch {s s' : MachineData} (hsp : s'.regs.SP = s.regs.SP)
    (hx : ∀ x, x ≠ .X16 → x ≠ .X17 → s'.regs.getXReg x = s.regs.getXReg x)
    (hst : s'.status = s.status) : armMach.Frame armCondReads s s' armScratch [] maskNone :=
  armFrame_upd_regs2 (armKeep_regs _ (fun _ => hsp) (fun y hy => by
    have h := ne_of_not_mem_armScratch hy
    exact hx y (fun e => h.1 (e ▸ rfl)) (fun e => h.2 (e ▸ rfl)))) (Or.inr hst)

private abbrev SpPost (v : BitVec 64) (s s' : MachineData) : Prop :=
  s'.regs.SP = UInt64.ofBitVec v ∧ (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
  s'.status = s.status ∧ s'.dmem = s.dmem

private theorem ofInt_toInt_shl12 (k : Nat) (hk : k < 4096) :
    BitVec.ofInt 64 ((Int64.ofNat k).toInt <<< (12 : Nat)) = BitVec.ofNat 64 (k * 4096) := by
  have hk1 : (Int64.ofNat k).toInt = (k : Int) := by
    rw [← Int64.toInt_toBitVec]
    change (BitVec.ofNat 64 k).toInt = (k : Int)
    rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
  rw [hk1]
  have hsh : (Int.ofNat k) <<< (12 : Nat) = Int.ofNat (k * 4096) := by
    change Int.ofNat (k <<< 12) = Int.ofNat (k * 4096)
    rw [Nat.shiftLeft_eq]
  rw [show ((k : Int) <<< (12 : Nat)) = Int.ofNat (k * 4096) from hsh]; rfl

private theorem armSpOp_wp [Host] (isSub : Bool) (n : Nat) (s : MachineData) :
    _root_.Program.wp (if isSub then armSubSp n else armAddSp n)
      (SpPost (if isSub then get s .SP - BitVec.ofNat 64 n
               else get s .SP + BitVec.ofNat 64 n) s) (fun _ _ => False) s := by
  have immStep (isSub' : Bool) (k : Nat) (sh : ImmShift) (hk : sh = .S12 → k < 4096)
      (s₀ : MachineData) :
      _root_.Program.wp
        [.instr (armInsI (if isSub' then
          .SUB_e (.low .SP .W64) (.low .SP .W64)
            (.imm { imm := .int64 (Int64.ofNat k), shift := sh })
        else
          .ADD_e (.low .SP .W64) (.low .SP .W64)
            (.imm { imm := .int64 (Int64.ofNat k), shift := sh })))]
        (SpPost (let d := match sh with
          | .S0 => BitVec.ofNat 64 k | .S12 => BitVec.ofNat 64 (k * 4096)
          if isSub' then get s₀ .SP - d else get s₀ .SP + d) s₀) (fun _ _ => False) s₀ := by
    cases isSub' <;> cases sh <;> (
      refine armWp_mono (armDirFallsTo_wp (fun {_} _ _ _ _ hkd => by
        simp only [↓reduceIte, Bool.false_eq_true, t_step_simp, Reg64s.getRegOrSp_sp64,
          RegWidth.bits]
        first
        | rw [ofInt_toInt_ofNat]
        | rw [ofInt_toInt_shl12 k (hk rfl)]
        exact hkd _ rfl)) ?_
      rintro _ rfl; exact ⟨rfl, fun _ _ => rfl, rfl, rfl⟩)
  have pool (op : BitVec 64 → BitVec 64 → BitVec 64) (d : Directive)
      (hd : armDirFallsTo d (wr s .X16 (BitVec.ofNat 64 n)) (fun s' => s' =
        { (wr s .X16 (BitVec.ofNat 64 n)) with regs :=
          { (wr s .X16 (BitVec.ofNat 64 n)).regs with
            SP := UInt64.ofBitVec (op (get s .SP) (BitVec.ofNat 64 n)) } })) :
      _root_.Program.wp [armLdrPool .X16 n, d]
        (SpPost (op (get s .SP) (BitVec.ofNat 64 n)) s) (fun _ _ => False) s := by
    open scoped LeanQbe.T.Arm64.IselStep in
    dsimp only [armLdrPool]; isel_steps
    refine armWp_mono (armDirFallsTo_wp hd) ?_; rintro _ rfl; exact ⟨by simp, fun x hx => by
      dsimp only; rw [getXReg_with_SP, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm], rfl, rfl⟩
  have go (b : Bool) :
      _root_.Program.wp (if b then armSubSp n else armAddSp n)
        (SpPost (if b then get s .SP - BitVec.ofNat 64 n
                 else get s .SP + BitVec.ofNat 64 n) s) (fun _ _ => False) s := by
    by_cases h12 : armFitsImm12 n = true
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, armAddSp, armAddSpIns,
          h12, emitClean, List.map_cons, List.map_nil]
        simpa using immStep false n .S0 (fun h => by cases h) s
      · simp only [↓reduceIte, armSubSp, armSubSpIns,
          h12, emitClean, List.map_cons, List.map_nil]
        simpa using immStep true n .S0 (fun h => by cases h) s
    · by_cases h24 : armFitsImm24 n = true
      · have hlt : n < 16777216 := by simpa [armFitsImm24, Nat.blt_eq] using h24
        have hdiv : n / 4096 < 4096 := by omega
        by_cases hmod : (n % 4096 == 0) = true
        · have hmul : n / 4096 * 4096 = n := by
            have hm : n % 4096 = 0 := beq_iff_eq.mp hmod; omega
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, armAddSp, armAddSpIns,
              h12, h24, hmod, emitClean, List.map_cons, List.map_nil]
            simpa [hmul] using immStep false (n / 4096) .S12 (fun _ => hdiv) s
          · simp only [↓reduceIte, Bool.false_eq_true, armSubSp, armSubSpIns,
              h12, h24, hmod, emitClean, List.map_cons, List.map_nil]
            simpa [hmul] using immStep true (n / 4096) .S12 (fun _ => hdiv) s
        · have hcomb : n / 4096 * 4096 + n % 4096 = n := by omega
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, armAddSp, armAddSpIns, h12, h24, hmod,
              emitClean, List.map_cons, List.map_nil]
            refine armWp_cons (by simpa using immStep false (n / 4096) .S12 (fun _ => hdiv) s) ?_
            rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
            refine armWp_mono (by
              simpa using immStep false (n % 4096) .S0 (fun h => by cases h) s₁) ?_
            rintro s' ⟨hsp2, hx2, hst2, hd2⟩
            have hsp₁ : get s₁ .SP = get s .SP + BitVec.ofNat 64 (n / 4096 * 4096) := by
              simp [get_sp, hsp1]
            refine ⟨?_, fun x hx => (hx2 x hx).trans (hx1 x hx), hst2.trans hst1, hd2.trans hd1⟩
            rw [hsp2, hsp₁]; congr 1; bv_omega
          · simp only [↓reduceIte, Bool.false_eq_true, armSubSp, armSubSpIns, h12, h24, hmod,
              emitClean, List.map_cons, List.map_nil]
            refine armWp_cons (by simpa using immStep true (n / 4096) .S12 (fun _ => hdiv) s) ?_
            rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
            refine armWp_mono (by
              simpa using immStep true (n % 4096) .S0 (fun h => by cases h) s₁) ?_
            rintro s' ⟨hsp2, hx2, hst2, hd2⟩
            have hsp₁ : get s₁ .SP = get s .SP - BitVec.ofNat 64 (n / 4096 * 4096) := by
              simp [get_sp, hsp1]
            refine ⟨?_, fun x hx => (hx2 x hx).trans (hx1 x hx), hst2.trans hst1, hd2.trans hd1⟩
            rw [hsp2, hsp₁]; congr 1; bv_omega
      · cases b <;> (
          simp only [↓reduceIte, Bool.false_eq_true, armSubSp, armSubSpIns, armAddSp, armAddSpIns,
            h12, h24, emitClean, List.map_cons, List.map_nil]
          exact pool _ _ (fun {_} _ _ _ _ hk => by
            simp only [t_step_simp, Reg64s.setRegOrSp_sp64, Reg64s.getRegOrSp_sp64, RegWidth.bits,
              ExtRegExpr.interp, BitVec.apply_extend, BitVec.unsigned, Reg64s.getRegOrZr64,
              RegOrZr.base]; rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact hk _ rfl))
  exact go isSub

private theorem armStAddr_fallsTo (r : XReg) (addr : AddrExpr) (a : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData) (hbase : addr.base = RegOrSp.SP)
    (hal : (get s .SP).toNat % 16 = 0)
    (haddr : ∀ [Labels] (p : Std.Rco Int64), addr.eval s p = (a, s))
    (hmem : (region a 8 ⋆ R) s.dmem) : armDirFallsTo (ins (.STR (zr r .W64) addr)) s
      (fun s' => s'.regs = s.regs ∧ s'.status = s.status ∧
        (cell64 a (get s (.reg r)) ⋆ R) s'.dmem) := by
  intro _ p _ _ _ hk
  simp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.interpStore,
    AddrExpr.checkSPAlignment, hbase, armCheckSP_eq_false s hal, Bool.false_eq_true, ↓reduceIte,
    haddr p, getRegOrZr_zr, RegWidth.bits, BitVec.setWidth_eq, ← get_reg]
  sym => kstep; kframe; kstep; tactic =>
  exact hk _ ⟨rfl, rfl, by framecalc⟩

private theorem armLdAddr_fallsTo (rd : XReg) (addr : AddrExpr) (a v : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData) (hbase : addr.base = RegOrSp.SP)
    (hal : (get s .SP).toNat % 16 = 0)
    (haddr : ∀ [Labels] (p : Std.Rco Int64), addr.eval s p = (a, s))
    (hmem : (cell64 a v ⋆ R) s.dmem) :
    armDirFallsTo (ins (.LDR (zr rd .W64) (.addr addr))) s (fun s' => s' = wr s rd v) := by
  intro _ p _ _ _ hk
  simp only [Directive.interp, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
    AddrExpr.interpLoad, AddrExpr.checkSPAlignment, hbase, armCheckSP_eq_false s hal,
    Bool.false_eq_true, ↓reduceIte, haddr p, MachineData.setRegOrZr, setRegOrZr_zr]
  sym => kstep; kframe; kstep; tactic =>
  simp only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl v, BitVec.setWidth_eq]
  exact hk _ rfl

private theorem armStSpXReg_wp [Host] (r : XReg) (o : Nat) {R : Mem 64 → Prop} (s : MachineData)
    (hr : r ≠ .X16) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (region (get s .SP + BitVec.ofNat 64 o) 8 ⋆ R) s.dmem) :
    _root_.Program.wp (armStSpXReg r o)
      (fun s' => s'.regs.SP = s.regs.SP ∧
        (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧ s'.status = s.status ∧
        (cell64 (get s .SP + BitVec.ofNat 64 o) (get s (.reg r)) ⋆ R) s'.dmem)
      (fun _ _ => False) s := by
  dsimp only [armStSpXReg, armStSpXRegIns]; simp only [emitClean_ite]; split
  · refine armWp_mono (armDirFallsTo_wp (armStAddr_fallsTo r (atOff .SP o) _ s rfl hal
      (fun p => by rw [armAtSp_eval]; rfl) hmem)) ?_; rintro s' ⟨hr', hst, hm⟩
    exact ⟨congrArg Reg64s.SP hr', fun _ _ => congrFun (congrArg Reg64s.getXReg hr') _, hst, hm⟩
  · refine armWp_cons (armLdrPoolBv_wp .X16 (BitVec.ofNat 64 o) s) ?_; rintro _ rfl
    refine armWp_mono (armDirFallsTo_wp (armStAddr_fallsTo r (armAtSpIdx .X16) _
      (wr s .X16 (BitVec.ofNat 64 o)) rfl (by simpa [get_sp] using hal)
      (fun p => by rw [armAtSpIdx_eval]; simp [get_sp]) hmem)) ?_; rintro s' ⟨hr', hst, hm⟩
    rw [get_wr_of_ne s .X16 _ (.reg r) (fun e => hr (XRegOrSp.reg.inj e))] at hm
    exact ⟨by simp [hr'], fun x hx => by
      rw [hr']; simp [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm], hst, hm⟩

private theorem armLdSpXReg_wp [Host] (rd : XReg) (o : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    (s : MachineData) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (cell64 (get s .SP + BitVec.ofNat 64 o) v ⋆ R) s.dmem) :
    _root_.Program.wp (armLdSpXReg rd o)
      (fun s' => s'.regs.SP = s.regs.SP ∧ s'.regs.getXReg rd = UInt64.ofBitVec v ∧
        (∀ x, x ≠ rd → x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
        s'.status = s.status ∧ s'.dmem = s.dmem) (fun _ _ => False) s := by
  dsimp only [armLdSpXReg, armLdSpXRegIns]; simp only [emitClean_ite]; split
  · refine armWp_mono (armDirFallsTo_wp (armLdAddr_fallsTo rd (atOff .SP o) _ v s rfl hal
      (fun p => by rw [armAtSp_eval]; rfl) hmem)) ?_; rintro _ rfl
    exact ⟨Reg64s.SP_setXReg _ _ _, Reg64s.getXReg_setXReg_same _ _ _,
      fun _ hx _ => Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm, rfl, rfl⟩
  · refine armWp_cons (armLdrPoolBv_wp .X16 (BitVec.ofNat 64 o) s) ?_; rintro _ rfl
    refine armWp_mono (armDirFallsTo_wp (armLdAddr_fallsTo rd (armAtSpIdx .X16) _ v
      (wr s .X16 (BitVec.ofNat 64 o)) rfl (by simpa [get_sp] using hal)
      (fun p => by rw [armAtSpIdx_eval]; simp [get_sp]) hmem)) ?_; rintro _ rfl
    refine ⟨by simp, Reg64s.getXReg_setXReg_same _ _ _, fun x hxrd hx16 => ?_, rfl, rfl⟩
    rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hxrd.symm,
      Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx16.symm]

private theorem armStpSpXReg_wp [Host] (r1 r2 : XReg) (o : Nat) {R : Mem 64 → Prop}
    (s : MachineData) (hr1 : r1 ≠ .X16) (hr2 : r2 ≠ .X16) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (region (get s .SP + BitVec.ofNat 64 o) 8 ⋆
      (region (get s .SP + BitVec.ofNat 64 (o + 8)) 8 ⋆ R)) s.dmem) :
    _root_.Program.wp (emitClean (armStpSpXRegIns r1 r2 o))
      (fun s' => s'.regs.SP = s.regs.SP ∧
        (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧ s'.status = s.status ∧
        (cell64 (get s .SP + BitVec.ofNat 64 o) (get s (.reg r1)) ⋆
          (cell64 (get s .SP + BitVec.ofNat 64 (o + 8)) (get s (.reg r2)) ⋆ R)) s'.dmem)
      (fun _ _ => False) s := by
  dsimp only [armStpSpXRegIns]; simp only [emitClean_ite]; split
  · refine armWp_mono (armDirFallsTo_wp (fun {_} _ _ _ _ hk => by
      simp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.checkSPAlignment,
        armCheckSP_eq_false s hal, Bool.false_eq_true, ↓reduceIte, armAtSp_eval, ← get_sp,
        getRegOrZr_zr, RegWidth.bits, BitVec.setWidth_eq, ← get_reg]
      sym => kstep; kframe; kstep; kframe; kstep; tactic =>
      exact hk _ ⟨rfl, fun _ _ => rfl, rfl, by framecalc⟩)) (fun _ h => h)
  · rw [emitClean_append]; refine armWp_append (armStSpXReg_wp r1 o s hr1 hal hmem) ?_
    rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩; have hsp : get s₁ .SP = get s .SP := by simp [get_sp, hsp1]
    refine armWp_mono (armStSpXReg_wp r2 (o + 8)
      (R := cell64 (get s .SP + BitVec.ofNat 64 o) (get s (.reg r1)) ⋆ R) s₁ hr2 (hsp ▸ hal)
      (by rw [hsp]; exact sep_cast hd1 (by ac_rfl))) ?_
    rintro s' ⟨hsp2, hx2, hst2, hd2⟩
    rw [hsp, show get s₁ (.reg r2) = get s (.reg r2) by
      rw [get_reg, hx1 r2 hr2]; exact (get_reg s r2).symm] at hd2
    exact ⟨hsp2.trans hsp1, fun x hx => (hx2 x hx).trans (hx1 x hx),
      hst2.trans hst1, sep_cast hd2 (by ac_rfl)⟩

private theorem armLdpSpXReg_wp [Host] (rd1 rd2 : XReg) (o : Nat) (v1 v2 : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData) (hrd : rd1 ≠ rd2) (hrd1 : rd1 ≠ .X16)
    (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (cell64 (get s .SP + BitVec.ofNat 64 o) v1 ⋆
      (cell64 (get s .SP + BitVec.ofNat 64 (o + 8)) v2 ⋆ R)) s.dmem) :
    _root_.Program.wp (emitClean (armLdpSpXRegIns rd1 rd2 o))
      (fun s' => s'.regs.SP = s.regs.SP ∧
        s'.regs.getXReg rd1 = UInt64.ofBitVec v1 ∧ s'.regs.getXReg rd2 = UInt64.ofBitVec v2 ∧
        (∀ x, x ≠ rd1 → x ≠ rd2 → x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
        s'.status = s.status ∧ s'.dmem = s.dmem) (fun _ _ => False) s := by
  dsimp only [armLdpSpXRegIns]; simp only [emitClean_ite]; split
  · refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr (wr s rd1 v1) rd2 v2)
      (fun {_} _ _ _ _ hk => by
        simp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.checkSPAlignment,
          armCheckSP_eq_false s hal, Bool.false_eq_true, ↓reduceIte, armAtSp_eval, ← get_sp,
          MachineData.setRegOrZr, setRegOrZr_zr]
        sym => kstep; kframe; kstep; kframe; kstep; tactic =>
        simp only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl v1,
          BitVec.ofInt_ofBytes_toBytes 64 8 rfl v2, BitVec.setWidth_eq]
        exact hk (wr (wr s rd1 v1) rd2 v2) rfl)) ?_
    rintro _ rfl; refine ⟨by simp, by
      rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hrd.symm, Reg64s.getXReg_setXReg_same],
      Reg64s.getXReg_setXReg_same _ _ _, fun x hx1 hx2 _ => by
        rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx2.symm,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx1.symm], rfl, rfl⟩
  · rw [emitClean_append]; refine armWp_append (armLdSpXReg_wp rd1 o v1 s hal hmem) ?_
    rintro s₁ ⟨hsp1, hrd1_eq, hx1, hst1, hd1⟩
    have hsp : get s₁ .SP = get s .SP := by simp [get_sp, hsp1]
    refine armWp_mono (armLdSpXReg_wp rd2 (o + 8) v2
      (R := cell64 (get s .SP + BitVec.ofNat 64 o) v1 ⋆ R) s₁ (hsp ▸ hal)
      (by rw [hsp, hd1]; exact sep_cast hmem (by ac_rfl))) ?_
    rintro s' ⟨hsp2, hrd2_eq, hx2, hst2, hd2⟩
    exact ⟨hsp2.trans hsp1, by rw [hx2 rd1 hrd hrd1, hrd1_eq], hrd2_eq,
      fun x hx1' hx2' hx16 => by rw [hx2 x hx2' hx16, hx1 x hx1' hx16],
      hst2.trans hst1, hd2.trans hd1⟩

private theorem armStpPreSp_wp [Host] (r1 r2 : XRegOrXzr) (n : Nat) {R : Mem 64 → Prop}
    (s : MachineData) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (region (get s .SP - BitVec.ofNat 64 n) 8 ⋆
      (region (get s .SP - BitVec.ofNat 64 n + 8#64) 8 ⋆ R)) s.dmem) :
    _root_.Program.wp [.instr (armStpPreSpI r1 r2 n)]
      (fun s' => s'.regs.SP = UInt64.ofBitVec (get s .SP - BitVec.ofNat 64 n) ∧
        (∀ x, s'.regs.getXReg x = s.regs.getXReg x) ∧ s'.status = s.status ∧
        (cell64 (get s .SP - BitVec.ofNat 64 n) (s.regs.getRegOrZr64 r1) ⋆
          (cell64 (get s .SP - BitVec.ofNat 64 n + 8#64) (s.regs.getRegOrZr64 r2) ⋆ R)) s'.dmem)
      (fun _ _ => False) s := by
  have htake : ∀ x : BitVec 64, x.take 64 = x := fun x => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.take]
  refine armWp_mono (armDirFallsTo_wp (fun {_} _ _ _ _ hk => by
    simp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.checkSPAlignment,
      armCheckSP_eq_false s hal, Bool.false_eq_true, ↓reduceIte, armAtSpPre_eval, ← get_sp,
      Reg64s.getRegOrZr, RegOrZr.base, RegWidth.bits, htake]
    sym => kstep; kframe; kstep; kframe; kstep; tactic =>
    exact hk _ ⟨rfl, fun _ => rfl, rfl, by
      dsimp only [Reg64s.getRegOrZr64]; framecalc⟩)) (fun _ h => h)

private theorem armLdpPostSp_wp [Host] (rd1 rd2 : XReg) (n : Nat) (v1 v2 : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData) (hrd : rd1 ≠ rd2) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (cell64 (get s .SP) v1 ⋆ (cell64 (get s .SP + 8#64) v2 ⋆ R)) s.dmem) :
    _root_.Program.wp [.instr (armLdpPostSpI rd1 rd2 n)]
      (fun s' => s'.regs.SP = UInt64.ofBitVec (get s .SP + BitVec.ofNat 64 n) ∧
        s'.regs.getXReg rd1 = UInt64.ofBitVec v1 ∧ s'.regs.getXReg rd2 = UInt64.ofBitVec v2 ∧
        (∀ x, x ≠ rd1 → x ≠ rd2 → s'.regs.getXReg x = s.regs.getXReg x) ∧
        s'.status = s.status ∧ s'.dmem = s.dmem) (fun _ _ => False) s := by
  let sSp : MachineData :=
    { s with regs := { s.regs with SP := UInt64.ofBitVec (get s .SP + BitVec.ofNat 64 n) } }
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr (wr sSp rd1 v1) rd2 v2)
    (fun {_} _ _ _ _ hk => by
      simp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.checkSPAlignment,
        armCheckSP_eq_false s hal, Bool.false_eq_true, ↓reduceIte, armAtSpPost_eval, ← get_sp,
        MachineData.setRegOrZr, setRegOrZr_zr]
      sym => kstep; kframe; kstep; kframe; kstep; tactic =>
      simp only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl v1,
        BitVec.ofInt_ofBytes_toBytes 64 8 rfl v2, BitVec.setWidth_eq]
      exact hk (wr (wr sSp rd1 v1) rd2 v2) rfl)) ?_
  rintro _ rfl
  refine ⟨by simp [sSp], by
    rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hrd.symm, Reg64s.getXReg_setXReg_same],
    Reg64s.getXReg_setXReg_same _ _ _, fun x hx1 hx2 => by
      rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx2.symm,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx1.symm]; rfl, rfl, rfl⟩

private theorem region8_exists_cell64 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 a v ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hdisj, hunion, hreg, hR⟩
  rcases region_to_array64 1 (by decide) hreg with ⟨xs, hlen, harr⟩
  rcases xs with _ | ⟨v, _ | _⟩
  · simp at hlen
  · simp only [array64_cons, array64_nil, sep_emp] at harr
    exact ⟨v, sep_iff.mpr ⟨m1, m2, hdisj, hunion, harr, hR⟩⟩
  · simp at hlen

private theorem armCanonAbiXReg_wp [Host] {t : Ty} {x : XReg} {v : Val t} (s : MachineData)
    (ht : t = .bool ∨ ∃ n ∈ [8, 16, 32], t = .bits n) (hh : GprHolds (get s (.reg x)) t v) :
    _root_.Program.wp (armCanonAbiXReg t x)
      (fun s' => ∃ s'', s' = s'' ∧ s''.regs = (wr s x (get s'' (.reg x))).regs ∧
        s''.status = s.status ∧ s''.dmem = s.dmem ∧ AbiGprHolds (get s'' (.reg x)) t v)
      (fun _ _ => False) s := by
  have mkS : ∀ {d : Directive} {n : Nat},
      armDirFallsTo d s (fun s' => s' = wr s x (((get s (.reg x)).setWidth n).setWidth 64)) →
      AbiGprHolds (((get s (.reg x)).setWidth n).setWidth 64) t v →
      _root_.Program.wp [d] (fun s' => ∃ s'', s' = s'' ∧
        s''.regs = (wr s x (get s'' (.reg x))).regs ∧ s''.status = s.status ∧
        s''.dmem = s.dmem ∧ AbiGprHolds (get s'' (.reg x)) t v) (fun _ _ => False) s :=
    fun hd hAbi => armWp_mono (armDirFallsTo_wp hd) (by rintro _ rfl; exact
      ⟨wr s x _, rfl, by simp [wr, get_wr_same], rfl, rfl, by simpa [get_wr_same] using hAbi⟩)
  have ubfm (k : Nat) (hk8 : k = 7 ∨ k = 15) :
      armDirFallsTo (ins (.UBFM (zr x .W64) (zr x .W64) 0 k)) s
        (fun s' => s' = wr s x (((get s (.reg x)).setWidth (k + 1)).setWidth 64)) :=
    fun {_} _ _ _ _ hk => by
      simp only [t_step_simp]; rcases hk8 with rfl | rfl <;>
        exact hk _ (by simp [evalUBFM, BitVec.take, BitVec.zeroExtend]; rfl)
  rcases ht with rfl | ⟨n, hn, rfl⟩
  · exact mkS (ubfm 7 (Or.inl rfl)) (abiGprHolds_bool_of_gprHolds hh)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; rcases hn with rfl | rfl | rfl
    · exact mkS (ubfm 7 (Or.inl rfl)) (abiGprHolds_bits_of_gprHolds hh)
    · exact mkS (ubfm 15 (Or.inr rfl)) (abiGprHolds_bits_of_gprHolds hh)
    · exact mkS (fun {_} _ _ _ _ hk => by
        simp only [t_step_simp, sh, Int64.toInt_zero, RegWidth.bits]
        rw [show ((0#32 ||| (s.regs.getXReg x).toBitVec.setWidth 32 <<< (0 : Int).toNat) :
          BitVec 32).setWidth 64 = ((get s (.reg x)).setWidth 32).setWidth 64 by simp [get_reg]]
        exact hk _ rfl) (abiGprHolds_bits_of_gprHolds hh)

/-! ## 3. `Arm64PairStepKit`: `STP`/`LDP` slot-pair frame induction -/

section Arm64PairStepKit

private abbrev SavePost (i : Nat) (rs : List Reg) (R : Mem 64 → Prop) (s s' : MachineData) : Prop :=
  s'.regs.SP = s.regs.SP ∧
  (∀ x, x ≠ .X16 → x ≠ .X17 → s'.regs.getXReg x = s.regs.getXReg x) ∧ s'.status = s.status ∧
  (array64 (get s .SP + BitVec.ofNat 64 (8 * i)) (rs.map (get s)) ⋆ R) s'.dmem

private abbrev RestorePost (rs : List Reg) (s₀ s s' : MachineData) : Prop :=
  get s' .SP = get s .SP ∧ (∀ r ∈ rs, get s' r = get s₀ r) ∧
  (∀ x, .reg x ∉ rs → x ≠ .X16 → x ≠ .X17 → get s' (.reg x) = get s (.reg x)) ∧
  s'.status = s.status ∧ s'.dmem = s.dmem

private theorem arm_cs_ne_scratch {x : XReg} (hx : .reg x ∈ armFrame.calleeSaved) :
    x ≠ .X16 ∧ x ≠ .X17 := ⟨fun e => by subst e; simp at hx, fun e => by subst e; simp at hx⟩

private theorem armSlotSt_wp [Host] (i : Nat) (r : Reg) {R : Mem 64 → Prop} (s : MachineData)
    (hr : r ∉ armScratch) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (region (get s .SP + BitVec.ofNat 64 (8 * i)) 8 ⋆ R) s.dmem) :
    _root_.Program.wp (armSlotSt i r)
      (fun s' => s'.regs.SP = s.regs.SP ∧
        (∀ x, x ≠ .X16 → x ≠ .X17 → s'.regs.getXReg x = s.regs.getXReg x) ∧ s'.status = s.status ∧
        (cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s r) ⋆ R) s'.dmem)
      (fun _ _ => False) s := by
  cases r with
  | reg x =>
    exact armWp_mono (armStSpXReg_wp x (8 * i) s
      (fun e => (ne_of_not_mem_armScratch hr).1 (e ▸ rfl)) hal hmem)
      (fun _ ⟨hsp', hx', hst', hdmem'⟩ => ⟨hsp', fun y hy16 _ => hx' y hy16, hst', hdmem'⟩)
  | SP =>
    dsimp only [armSlotSt, armSlotStIns]; simp only [emitClean_append]
    refine armWp_cons (armMovToX_wp .X17 .SP s) ?_; rintro _ rfl
    refine armWp_mono (armStSpXReg_wp .X17 (8 * i) _ (by decide)
      (by simpa [get_sp] using hal) (by simpa [get_sp] using hmem)) ?_
    rintro s' ⟨hsp', hx', hst', hdmem'⟩
    rw [get_wr_same] at hdmem'; simp only [get_sp, Reg64s.SP_setXReg] at hsp' hdmem'
    exact ⟨hsp', fun y hy16 hy17 => by
      rw [hx' y hy16, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hy17.symm], hst', hdmem'⟩

private theorem armSlotLd_wp [Host] (rd : Reg) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    (s : MachineData) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) v ⋆ R) s.dmem) :
    _root_.Program.wp (armSlotLd rd i)
      (fun s' => get s' rd = v ∧ (∀ r, r ≠ rd → r ∉ armScratch → get s' r = get s r) ∧
        s'.status = s.status ∧ s'.dmem = s.dmem) (fun _ _ => False) s := by
  cases rd with
  | reg x =>
    refine armWp_mono (armLdSpXReg_wp x (8 * i) v s hal hmem) ?_
    rintro s' ⟨hsp', hrx, hx', hst', hdmem'⟩
    refine ⟨by simp [get_reg, hrx], fun r hr1 hr2 => ?_, hst', hdmem'⟩
    cases r with | SP => simp [get_sp, hsp'] | reg y =>
      exact congrArg UInt64.toBitVec (hx' y (fun e => hr1 (e ▸ rfl))
        (fun e => hr2 (by simp [e, armScratch])))
  | SP =>
    dsimp only [armSlotLd, armSlotLdIns]; simp only [emitClean_append]
    refine armWp_append (armLdSpXReg_wp .X17 (8 * i) v s hal hmem) ?_
    rintro s₁ ⟨_, hx17, hx1, hst1, hdmem1⟩
    refine armWp_mono (armMovToSp_wp .X17 s₁) ?_; rintro _ rfl
    refine ⟨by simp [get_sp, get_reg, hx17], fun r hr1 hr2 => ?_, hst1, hdmem1⟩
    cases r with | SP => exact absurd rfl hr1 | reg y =>
      have hy := ne_of_not_mem_armScratch hr2; simp only [get_reg, getXReg_with_SP]
      exact congrArg UInt64.toBitVec (hx1 y (fun e => hy.2 (e ▸ rfl)) (fun e => hy.1 (e ▸ rfl)))

private theorem arm_save_step_tl {i : Nat} {stepRs restRs : List Reg} {R Rmid : Mem 64 → Prop}
    {s s₁ s' : MachineData} (hrest : ∀ r ∈ restRs, r ∉ armScratch)
    (hsp1 : s₁.regs.SP = s.regs.SP) (hst1 : s₁.status = s.status) (hsp2 : s'.regs.SP = s₁.regs.SP)
    (hx1 : ∀ x, x ≠ .X16 → x ≠ .X17 → s₁.regs.getXReg x = s.regs.getXReg x)
    (hx2 : ∀ x, x ≠ .X16 → x ≠ .X17 → s'.regs.getXReg x = s₁.regs.getXReg x)
    (hst2 : s'.status = s₁.status) (hm2 : (array64 (get s₁ .SP + BitVec.ofNat 64
      (8 * (i + stepRs.length))) (restRs.map (get s₁)) ⋆ Rmid) s'.dmem)
    (harr : ∀ m, (array64 (get s .SP + BitVec.ofNat 64 (8 * (i + stepRs.length)))
      (restRs.map (get s)) ⋆ Rmid) m → (array64 (get s .SP + BitVec.ofNat 64 (8 * i))
      ((stepRs ++ restRs).map (get s)) ⋆ R) m) : SavePost i (stepRs ++ restRs) R s s' := by
  have hsp : get s₁ .SP = get s .SP := by simp [get_sp, hsp1]
  have hmap : restRs.map (get s₁) = restRs.map (get s) := List.map_congr_left fun r hr => by
    cases r with | SP => exact hsp | reg x =>
      have hx := ne_of_not_mem_armScratch (hrest _ hr)
      simp [get_reg, hx1 x (fun e => hx.1 (e ▸ rfl)) (fun e => hx.2 (e ▸ rfl))]
  rw [hsp, hmap] at hm2
  exact ⟨hsp2.trans hsp1, fun x a b => (hx2 x a b).trans (hx1 x a b), hst2.trans hst1, harr _ hm2⟩

private theorem arm_save_pair_step [Host] {i : Nat} {x1 x2 : XReg} {rs' : List Reg}
    {R : Mem 64 → Prop} {s : MachineData} (hr1 : x1 ≠ .X16) (hr2 : x2 ≠ .X16)
    (hrs : ∀ r ∈ rs', r ∉ armScratch) (hlen : 8 + (8 + 8 * rs'.length) ≤ 2 ^ 64)
    (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (region (get s .SP + BitVec.ofNat 64 (8 * i)) (8 + (8 + 8 * rs'.length)) ⋆ R) s.dmem)
    (ih : ∀ s₁ R₁, (get s₁ .SP).toNat % 16 = 0 →
      (region (get s₁ .SP + BitVec.ofNat 64 (8 * (i + 2))) (8 * rs'.length) ⋆ R₁) s₁.dmem →
      _root_.Program.wp (armSaveRegs (i + 2) rs') (SavePost (i + 2) rs' R₁ s₁)
        (fun _ _ => False) s₁) :
    _root_.Program.wp (armSaveRegs i (.reg x1 :: .reg x2 :: rs'))
      (SavePost i (.reg x1 :: .reg x2 :: rs') R s) (fun _ _ => False) s := by
  dsimp only [armSaveRegs, armSaveRegsIns]; rw [emitClean_append]
  rw [region_split hlen, region_split (by omega)] at hmem
  refine armWp_append (armStpSpXReg_wp x1 x2 (8 * i)
    (R := region (get s .SP + BitVec.ofNat 64 (8 * (i + 2))) (8 * rs'.length) ⋆ R)
    s hr1 hr2 hal (by framecalc using hmem)) ?_; rintro s₁ ⟨hsp1, hx1, hst1, hdmem1⟩
  have hsp : get s₁ .SP = get s .SP := by simp [get_sp, hsp1]
  refine armWp_mono (ih s₁ (cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s (.reg x1)) ⋆
      (cell64 (get s .SP + BitVec.ofNat 64 (8 * i + 8)) (get s (.reg x2)) ⋆ R))
    (hsp ▸ hal) (by rw [hsp]; exact sep_cast hdmem1 (by ac_rfl))) ?_
  rintro s' ⟨hsp2, hx2, hst2, hm2⟩
  exact arm_save_step_tl (stepRs := [.reg x1, .reg x2]) hrs hsp1 hst1 hsp2
    (fun x h16 _ => hx1 x h16) hx2 hst2 hm2 fun _ hm => by
      simp only [List.cons_append, List.nil_append, List.map_cons, array64_cons,
        List.length_cons, List.length_nil] at hm ⊢; framecalc

private theorem arm_save_single_step [Host] {i : Nat} {r1 : Reg} {rest : List Reg}
    {R : Mem 64 → Prop} {s : MachineData}
    (h1 : r1 ∉ armScratch) (hrest : ∀ r ∈ rest, r ∉ armScratch)
    (hi : armSaveRegsIns i (r1 :: rest) = armSlotStIns i r1 ++ armSaveRegsIns (i + 1) rest)
    (hl : 8 + 8 * rest.length ≤ 2 ^ 64) (hal : (get s .SP).toNat % 16 = 0)
    (hm : (region (get s .SP + BitVec.ofNat 64 (8 * i)) (8 + 8 * rest.length) ⋆ R) s.dmem)
    (ih : ∀ s₁ R₁, (get s₁ .SP).toNat % 16 = 0 →
      (region (get s₁ .SP + BitVec.ofNat 64 (8 * (i + 1))) (8 * rest.length) ⋆ R₁) s₁.dmem →
      _root_.Program.wp (armSaveRegs (i + 1) rest) (SavePost (i + 1) rest R₁ s₁)
        (fun _ _ => False) s₁) :
    _root_.Program.wp (armSaveRegs i (r1 :: rest))
      (SavePost i (r1 :: rest) R s) (fun _ _ => False) s := by
  dsimp only [armSaveRegs]; rw [hi, emitClean_append]
  rw [region_split hl] at hm
  refine armWp_append (armSlotSt_wp i r1
    (R := region (get s .SP + BitVec.ofNat 64 (8 * (i + 1))) (8 * rest.length) ⋆ R)
    s h1 hal (by framecalc using hm)) ?_
  rintro s₁ ⟨hsp1, hx1, hst1, hdmem1⟩; have hsp : get s₁ .SP = get s .SP := by simp [get_sp, hsp1]
  refine armWp_mono (ih s₁ (cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s r1) ⋆ R)
    (hsp ▸ hal) (by rw [hsp]; exact sep_cast hdmem1 (by ac_rfl))) ?_
  rintro s' ⟨hsp2, hx2, hst2, hm2⟩
  exact arm_save_step_tl (stepRs := [r1]) hrest hsp1 hst1 hsp2 hx1 hx2 hst2 hm2 fun _ hm' => by
    simp only [List.cons_append, List.nil_append, List.map_cons, array64_cons, List.length_cons,
      List.length_nil] at hm' ⊢; framecalc

private theorem armSaveRegs_wp [Host] (i : Nat) (rs : List Reg) {R : Mem 64 → Prop}
    (s : MachineData) (hlen : 8 * i + 8 * rs.length ≤ 2 ^ 64)
    (hrs : ∀ r ∈ rs, r ∉ armScratch) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (region (get s .SP + BitVec.ofNat 64 (8 * i)) (8 * rs.length) ⋆ R) s.dmem) :
    _root_.Program.wp (armSaveRegs i rs) (SavePost i rs R s) (fun _ _ => False) s := by
  match rs with
  | [] =>
    simp only [List.length_nil, Nat.mul_zero, region_zero, emp_sep] at hmem
    exact armWp_nil ⟨rfl, fun _ _ _ => rfl, rfl,
      by simpa [List.map_nil, array64_nil, emp_sep] using hmem⟩
  | [r] =>
    refine armWp_mono (armSlotSt_wp i r s (hrs r List.mem_cons_self) hal (by simpa using hmem)) ?_
    rintro s' ⟨hsp', hx', hst', hdmem'⟩; exact ⟨hsp', hx', hst',
      by simpa only [List.map_cons, List.map_nil, array64_cons, array64_nil, sep_emp] using hdmem'⟩
  | r1 :: r2 :: rs' =>
    have htl : ∀ r ∈ r2 :: rs', r ∉ armScratch := fun r hr => hrs r (List.mem_cons_of_mem _ hr)
    have h1 := hrs r1 List.mem_cons_self
    have step1 (hi : armSaveRegsIns i (r1 :: r2 :: rs') =
        armSlotStIns i r1 ++ armSaveRegsIns (i + 1) (r2 :: rs')) :=
      arm_save_single_step (R := R) h1 htl hi (by simp only [List.length_cons] at hlen ⊢; omega) hal
        (by framecalc) (fun s₁ _ hal₁ h => armSaveRegs_wp (i + 1) (r2 :: rs') s₁
          (by simp only [List.length_cons] at hlen ⊢; omega) htl hal₁ h)
    cases r1 with
    | SP => exact step1 (by cases r2 <;> rfl)
    | reg x1 => cases r2 with
      | SP => exact step1 rfl
      | reg x2 =>
        have hrs' : ∀ r ∈ rs', r ∉ armScratch := fun r hr => htl r (List.mem_cons_of_mem _ hr)
        exact arm_save_pair_step (R := R) (fun e => (ne_of_not_mem_armScratch h1).1 (e ▸ rfl))
          (fun e => (ne_of_not_mem_armScratch (htl _ List.mem_cons_self)).1 (e ▸ rfl))
          hrs' (by simp only [List.length_cons] at hlen; omega) hal (by framecalc)
          (fun s₁ _ hal₁ h => armSaveRegs_wp (i + 2) rs' s₁
            (by simp only [List.length_cons] at hlen; omega) hrs' hal₁ h)
termination_by rs.length
decreasing_by all_goals simp only [List.length_cons]; omega

private theorem arm_restore_pair_step [Host] {i : Nat} {x1 x2 : XReg} {rs' : List Reg}
    {R : Mem 64 → Prop} {s₀ s : MachineData}
    (hnd : (XRegOrSp.reg x1 :: XRegOrSp.reg x2 :: rs').Nodup)
    (hsub : ∀ r ∈ (XRegOrSp.reg x1 :: XRegOrSp.reg x2 :: rs'), r ≠ .SP ∧ r ∉ armScratch)
    (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (array64 (get s .SP + BitVec.ofNat 64 (8 * i))
      ((XRegOrSp.reg x1 :: XRegOrSp.reg x2 :: rs').map (get s₀)) ⋆ R) s.dmem)
    (ih : ∀ s₁ R₁, (get s₁ .SP).toNat % 16 = 0 →
      (array64 (get s₁ .SP + BitVec.ofNat 64 (8 * (i + 2))) (rs'.map (get s₀)) ⋆ R₁) s₁.dmem →
      _root_.Program.wp (armRestoreRegs (i + 2) rs')
        (RestorePost rs' s₀ s₁) (fun _ _ => False) s₁) :
    _root_.Program.wp (armRestoreRegs i (.reg x1 :: .reg x2 :: rs'))
      (RestorePost (.reg x1 :: .reg x2 :: rs') s₀ s) (fun _ _ => False) s := by
  have hr12 : x1 ≠ x2 := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
  have h1s := ne_of_not_mem_armScratch (hsub (.reg x1) List.mem_cons_self).2
  have h2s := ne_of_not_mem_armScratch
    (hsub (.reg x2) (List.mem_cons_of_mem _ List.mem_cons_self)).2
  have hr1_16 : x1 ≠ .X16 := fun e => h1s.1 (e ▸ rfl)
  have hr1_17 : x1 ≠ .X17 := fun e => h1s.2 (e ▸ rfl)
  have hr2_16 : x2 ≠ .X16 := fun e => h2s.1 (e ▸ rfl)
  have hr2_17 : x2 ≠ .X17 := fun e => h2s.2 (e ▸ rfl)
  simp only [List.map_cons, array64_cons] at hmem
  have hmem' : (cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s₀ (.reg x1)) ⋆
      (cell64 (get s .SP + BitVec.ofNat 64 (8 * i + 8)) (get s₀ (.reg x2)) ⋆
        (array64 (get s .SP + BitVec.ofNat 64 (8 * (i + 2))) (rs'.map (get s₀)) ⋆ R)))
      s.dmem := by framecalc
  dsimp only [armRestoreRegs, armRestoreRegsIns]; rw [emitClean_append]
  refine armWp_append (armLdpSpXReg_wp x1 x2 (8 * i) (get s₀ (.reg x1)) (get s₀ (.reg x2))
    s hr12 hr1_16 hal hmem') ?_; rintro s₁ ⟨hsp1, hr1_eq, hr2_eq, hx1, hst1, hd1⟩
  have hsp : get s₁ .SP = get s .SP := by simp only [get_sp, hsp1]
  refine armWp_mono (ih s₁ (cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s₀ (.reg x1)) ⋆
      (cell64 (get s .SP + BitVec.ofNat 64 (8 * i + 8)) (get s₀ (.reg x2)) ⋆ R))
    (hsp ▸ hal) (by rw [hsp, hd1]; exact sep_cast hmem' (by ac_rfl))) ?_
  rintro s' ⟨hsp2, hres2, hx2, hst2, hd2⟩
  refine ⟨hsp2.trans hsp, fun q hq => ?_, fun x hx h16 h17 => ?_, hst2.trans hst1, hd2.trans hd1⟩
  · rcases List.mem_cons.mp hq with rfl | hq
    · rw [hx2 x1 (fun hm => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hm)) hr1_16 hr1_17,
        get_reg, hr1_eq]
    · rcases List.mem_cons.mp hq with rfl | hq
      · rw [hx2 x2 (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hr2_16 hr2_17, get_reg, hr2_eq]
      · exact hres2 q hq
  · simp only [List.mem_cons, XRegOrSp.reg.injEq, not_or] at hx
    rw [hx2 x hx.2.2 h16 h17, get_reg, hx1 x hx.1 hx.2.1 h16]; rfl

private theorem armRestoreRegs_wp [Host] (i : Nat) (rs : List Reg) {R : Mem 64 → Prop}
    (s₀ s : MachineData) (hnd : rs.Nodup) (hsub : ∀ r ∈ rs, r ≠ .SP ∧ r ∉ armScratch)
    (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (array64 (get s .SP + BitVec.ofNat 64 (8 * i)) (rs.map (get s₀)) ⋆ R) s.dmem) :
    _root_.Program.wp (armRestoreRegs i rs) (RestorePost rs s₀ s) (fun _ _ => False) s := by
  match rs with
  | [] =>
    exact armWp_nil ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ _ _ _ => rfl, rfl, rfl⟩
  | [r] =>
    have hsp_ne : .SP ≠ r := (hsub r List.mem_cons_self).1.symm
    have hmem1 : (cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s₀ r) ⋆ R) s.dmem := by
      simpa only [List.map_cons, List.map_nil, array64_cons, array64_nil, sep_emp] using hmem
    refine armWp_mono (armSlotLd_wp r i (get s₀ r) s hal hmem1) ?_; rintro s' ⟨hr, hk, hst', hd⟩
    refine ⟨hk .SP hsp_ne (by simp [armScratch]), fun q hq => ?_, fun x h1 h16 h17 => ?_, hst', hd⟩
    · simp only [List.mem_singleton] at hq; subst hq; exact hr
    · exact hk (.reg x) (fun e => h1 (by simp [e])) (fun h => by
        simp only [armScratch, List.mem_cons, List.not_mem_nil, or_false, XRegOrSp.reg.injEq] at h
        exact h.elim h16 h17)
  | .SP :: _ => exact absurd rfl (hsub .SP List.mem_cons_self).1
  | .reg _ :: .SP :: _ =>
    exact absurd rfl (hsub .SP (List.mem_cons_of_mem _ List.mem_cons_self)).1
  | .reg x1 :: .reg x2 :: rs' =>
    have hnd' : rs'.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    have hsub' : ∀ r ∈ rs', r ≠ .SP ∧ r ∉ armScratch := fun r hr =>
      hsub r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    exact arm_restore_pair_step hnd hsub hal hmem (fun s₁ _ hal₁ hm₁ =>
      armRestoreRegs_wp (i + 2) rs' s₀ s₁ hnd' hsub' hal₁ hm₁)
termination_by rs.length
decreasing_by simp only [List.length_cons]; omega

end Arm64PairStepKit

/-! ## 4. `FrameTarget` snippet specifications -/

private theorem armPrologue_spec {h : Host} {k ns : Nat} {s : MachineData} {ra : Int64}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hra : get s (.reg .X30) = ra.toBitVec) (hsp : (get s .SP).toNat % 16 = 0)
    (hF : armFrameSize ns ≤ 2 ^ 64)
    (hmem : s.dmem =⋆ region (get s .SP) 0 ⋆
      region (get s .SP - BitVec.ofNat 64 (armFrameSize ns)) (armFrameSize ns) ⋆ G) :
    armMach.FallsTo armCondReads h k (armPrologue ns).1 (.SP :: [.reg .X30] ++ armScratch) []
      (armPrologue ns).2 s (fun s' => get s' .SP = get s .SP - BitVec.ofNat 64 (armFrameSize ns) ∧
        (s'.dmem =⋆ (cell64 (get s .SP - BitVec.ofNat 64 (armFrameSize ns) + BitVec.ofNat 64
          (8 * ns)) ra.toBitVec ⋆ region (get s .SP - BitVec.ofNat 64 (armFrameSize ns) +
          BitVec.ofNat 64 (8 * ns) + 8#64) (armFrameSize ns - 8 * ns - 8)) ⋆
          region (get s .SP - BitVec.ofNat 64 (armFrameSize ns)) (8 * ns) ⋆ G)) post := by
  letI := h; rw [region_zero, emp_sep, region_frame_split_ra (armFrameSize_ge ns) hF] at hmem
  let sp' := get s .SP - BitVec.ofNat 64 (armFrameSize ns)
  have hm' : s.dmem =⋆ region (sp' + BitVec.ofNat 64 (8 * ns)) 8 ⋆ (region sp' (8 * ns) ⋆
      region (sp' + BitVec.ofNat 64 (8 * ns) + 8#64) (armFrameSize ns - 8 * ns - 8) ⋆ G) :=
    sep_cast hmem (by dsimp only [sp']; ac_rfl)
  apply armFallsTo_of_wp; dsimp only [armPrologue, armPrologueIns]
  cases ns with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, emitClean, List.map_cons, List.map_nil]
    have hm0 : (region (get s .SP - BitVec.ofNat 64 16) 8 ⋆
        (region (get s .SP - BitVec.ofNat 64 16 + 8#64) 8 ⋆ G)) s.dmem := by
      dsimp only [sp', armFrameSize] at hm'
      simp only [Nat.mul_zero, region_zero, emp_sep, BitVec.add_zero] at hm'
      exact hm'
    refine armWp_mono (armStpPreSp_wp (.reg .X30) .XZR 16 s hsp hm0) ?_
    rintro s' ⟨hsp', hx', hst', hd'⟩
    have hra' : s.regs.getRegOrZr64 (.reg .X30) = ra.toBitVec := by
      simpa [Reg64s.getRegOrZr64, get_reg] using hra
    rw [hra'] at hd'
    have hd'' : (cell64 (get s .SP - 16#64) ra.toBitVec ⋆
        (region (get s .SP - 16#64 + 8#64) 8 ⋆ G)) s'.dmem :=
      sep_mono_r (fun _ hm => sep_mono (fun _ => cell64_region) hm) hd'
    refine ⟨⟨by simp [get_sp, hsp', armFrameSize], ?_⟩,
      armFrame_upd_regs2 (armKeep_regs _ (fun e => absurd List.mem_cons_self e)
        (fun x _ => hx' x)) (Or.inr hst')⟩
    dsimp only [armFrameSize]
    simp only [Nat.mul_zero, region_zero, BitVec.add_zero]
    exact sep_cast hd'' (by ac_rfl)
  | succ ns' =>
    simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, emitClean_append]
    refine armWp_append (armSpOp_wp true (armFrameSize (ns' + 1)) s) ?_
    rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
    have hsp₁ : get s₁ .SP = sp' := by simp [get_sp, hsp1, sp']
    refine armWp_mono (armStSpXReg_wp .X30 (8 * (ns' + 1)) s₁ (by decide)
      (hsp₁ ▸ aligned16_sub hsp (armFrameSize_mod (ns' + 1))) (by rw [hsp₁, hd1]; exact hm')) ?_
    rintro s' ⟨hsp2, hx2, hst2, hm2⟩
    rw [hsp₁, show get s₁ (.reg .X30) = ra.toBitVec by
      rw [get_reg, hx1 .X30 (by decide)]; exact hra] at hm2; dsimp only [sp'] at hm2
    refine ⟨⟨by simp [get_sp, hsp2, hsp1], sep_cast hm2 (by ac_rfl)⟩,
      armFrame_upd_regs2 (armKeep_regs _ (fun e => absurd List.mem_cons_self e) (fun x hx => by
        have h16 : x ≠ .X16 := fun e => hx (by simp [e, armScratch])
        rw [hx2 x h16, hx1 x h16])) (Or.inr (hst2.trans hst1))⟩

private theorem armEpilogue_spec {h : Host} {k ns : Nat} {s : MachineData} {ra : Int64}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hsp : (get s .SP).toNat % 16 = 0) (hF : armFrameSize ns ≤ 2 ^ 64)
    (hmem : s.dmem =⋆ (cell64 (get s .SP + BitVec.ofNat 64 (armFrameSize ns) -
        BitVec.ofNat 64 (armFrameSize ns) + BitVec.ofNat 64 (8 * ns)) ra.toBitVec ⋆
      region (get s .SP + BitVec.ofNat 64 (armFrameSize ns) - BitVec.ofNat 64 (armFrameSize ns) +
        BitVec.ofNat 64 (8 * ns) + 8#64) (armFrameSize ns - 8 * ns - 8)) ⋆ G) :
    armMach.FallsTo armCondReads h k (armEpilogue ns).1 (.SP :: [.reg .X30] ++ armScratch) []
      (armEpilogue ns).2 s (fun s' => get s' .SP = get s .SP + BitVec.ofNat 64 (armFrameSize ns) ∧
        get s' (.reg .X30) = ra.toBitVec ∧ (s'.dmem =⋆ region (get s .SP +
          BitVec.ofNat 64 (armFrameSize ns)) 0 ⋆ region (get s .SP + BitVec.ofNat 64 (8 * ns))
          (armFrameSize ns - 8 * ns) ⋆ G)) post := by
  letI := h; have hge := armFrameSize_ge ns; rw [BitVec.add_sub_cancel] at hmem
  apply armFallsTo_of_wp; dsimp only [armEpilogue, armEpilogueIns]
  cases ns with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, emitClean, List.map_cons, List.map_nil]
    have hm0 : (region (get s .SP + 8#64) 8 ⋆ (cell64 (get s .SP) ra.toBitVec ⋆ G)) s.dmem := by
      dsimp only [armFrameSize] at hmem
      simp only [Nat.mul_zero, BitVec.add_zero] at hmem
      exact sep_cast hmem (by ac_rfl)
    obtain ⟨vpad, hvpad⟩ := region8_exists_cell64 hm0
    refine armWp_mono (armLdpPostSp_wp .X30 .X16 16 ra.toBitVec vpad (R := G) s (by decide) hsp
      (sep_cast hvpad (by ac_rfl))) ?_
    rintro s' ⟨hsp', hx30, _, hx', hst', hd'⟩
    refine ⟨⟨by simp [get_sp, hsp', armFrameSize], by simp [get_reg, hx30], by
      rw [hd']; framecalc using hmem⟩,
      armFrame_upd_regs2 (armKeep_regs _ (fun e => absurd List.mem_cons_self e) (fun x hx =>
        hx' x (fun e => hx (by simp [e])) (fun e => hx (by simp [e, armScratch])))) (Or.inr hst')⟩
  | succ ns' =>
    simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, emitClean_append]
    refine armWp_append (armLdSpXReg_wp .X30 (8 * (ns' + 1)) ra.toBitVec
      (R := region (get s .SP + BitVec.ofNat 64 (8 * (ns' + 1)) + 8#64)
        (armFrameSize (ns' + 1) - 8 * (ns' + 1) - 8) ⋆ G)
      s hsp (sep_cast hmem (by ac_rfl))) ?_
    rintro s₁ ⟨hsp1, hx30, hx1, hst1, hd1⟩
    refine armWp_mono (armSpOp_wp false (armFrameSize (ns' + 1)) s₁) ?_
    rintro s' ⟨hsp2, hx2, hst2, hd2⟩
    refine ⟨⟨by simp [get_sp, hsp2, hsp1], by rw [get_reg, hx2 .X30 (by decide), hx30], by
      rw [hd2, hd1]; framecalc using hmem⟩,
      armFrame_upd_regs2 (armKeep_regs _ (fun e => absurd List.mem_cons_self e) (fun x hx => by
        have h16 : x ≠ .X16 := fun e => hx (by simp [e, armScratch])
        rw [hx2 x h16, hx1 x (fun e => hx (by simp [e])) h16])) (Or.inr (hst2.trans hst1))⟩

private theorem armSlotSt_spec {h : Host} {k i : Nat} {r : Reg} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hr : r ∉ armScratch) (hsp : (get s .SP).toNat % 16 = 0)
    (hmem : s.dmem =⋆ region (get s .SP + BitVec.ofNat 64 (8 * i)) 8 ⋆ G) :
    armMach.FallsTo armCondReads h k (armSlotSt i r) armScratch [] maskNone s
      (fun s' => s'.dmem =⋆ cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s r) ⋆ G) post :=
  letI := h; armFallsTo_of_wp (armWp_mono (armSlotSt_wp i r s hr hsp hmem)
    (fun _ ⟨hsp', hx', hst', hd⟩ => ⟨hd, armFrame_keep_scratch hsp' hx' hst'⟩))

private theorem armSlotLd_spec {h : Host} {k i : Nat} {rd : Reg} {v : BitVec 64} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (_hrd : rd ∉ armScratch) (hsp : (get s .SP).toNat % 16 = 0)
    (hmem : s.dmem =⋆ cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) v ⋆ G) :
    armMach.FallsTo armCondReads h k (armSlotLd rd i) (rd :: armScratch) [] maskNone s
      (fun s' => get s' rd = v ∧ s'.dmem = s.dmem) post :=
  letI := h; armFallsTo_of_wp (armWp_mono (armSlotLd_wp rd i v s hsp hmem)
    (fun _ ⟨hv, hk, hst', hd⟩ => ⟨⟨hv, hd⟩, armFrame_upd_regs2 (fun r hr => by
      rw [List.mem_cons, not_or] at hr; exact hk r hr.1 hr.2) (Or.inr hst')⟩))

private theorem armSaveRegs_spec {h : Host} {k i : Nat} {rs : List Reg} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hlen : 8 * i + 8 * rs.length ≤ 2 ^ 64) (hrs : ∀ r ∈ rs, r ∉ armScratch)
    (hsp : (get s .SP).toNat % 16 = 0)
    (hmem : s.dmem =⋆ region (get s .SP + BitVec.ofNat 64 (8 * i)) (8 * rs.length) ⋆ G) :
    armMach.FallsTo armCondReads h k (armSaveRegs i rs) armScratch [] maskNone s
      (fun s' => s'.dmem =⋆ array64 (get s .SP + BitVec.ofNat 64 (8 * i)) (rs.map (get s)) ⋆ G)
      post :=
  letI := h; armFallsTo_of_wp (armWp_mono (armSaveRegs_wp i rs s hlen hrs hsp hmem)
    (fun _ ⟨hsp', hx', hst', hd⟩ => ⟨hd, armFrame_keep_scratch hsp' hx' hst'⟩))

private theorem armRestoreRegs_spec {h : Host} {k i : Nat} {rs : List Reg} {s₀ s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hnd : rs.Nodup) (hsub : ∀ r ∈ rs, r ∈ armFrame.calleeSaved)
    (hsp : (get s .SP).toNat % 16 = 0)
    (hmem : s.dmem =⋆ array64 (get s .SP + BitVec.ofNat 64 (8 * i)) (rs.map (get s₀)) ⋆ G) :
    armMach.FallsTo armCondReads h k (armRestoreRegs i rs) (rs ++ armScratch) [] maskNone s
      (fun s' => (∀ r ∈ rs, get s' r = get s₀ r) ∧ s'.dmem = s.dmem) post := by
  letI := h
  refine armFallsTo_of_wp (armWp_mono (armRestoreRegs_wp i rs s₀ s hnd (fun r hr => by
    have hcs := hsub r hr
    refine ⟨fun e => by subst e; simp at hcs, fun hsc => ?_⟩
    simp only [armScratch, List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl <;> simp at hcs) hsp hmem) ?_)
  rintro s' ⟨hsp', hres, hx', hst', hd⟩; refine ⟨⟨hres, hd⟩, armFrame_upd_regs2 (fun r hr => ?_)
    (Or.inr hst')⟩; rw [List.mem_append, not_or] at hr
  cases r with | SP => exact hsp' | reg x =>
    have hsc := ne_of_not_mem_armScratch hr.2
    exact hx' x hr.1 (fun e => hsc.1 (e ▸ rfl)) (fun e => hsc.2 (e ▸ rfl))

private theorem armCanonAbi_spec {h : Host} {k : Nat} {t : Ty} {r : Reg} {v : Val t}
    {s : MachineData} {post : MachineState → Prop}
    (ht : t = .bool ∨ ∃ n ∈ [8, 16, 32, 64], t = .bits n)
    (_hr : r ∉ armScratch) (hh : GprHolds (get s r) t v) :
    armMach.FallsTo armCondReads h k (armCanonAbi t r).1 (r :: armScratch) []
      (armCanonAbi t r).2 s (fun s' => AbiGprHolds (get s' r) t v ∧ s'.dmem = s.dmem) post := by
  letI := h
  by_cases h64 : t = .bits 64
  · subst h64; cases r <;> exact Machine.FallsTo.nil ⟨abiGprHolds_bits64_of_gprHolds hh, rfl⟩
  · have htS : t = .bool ∨ ∃ n ∈ [8, 16, 32], t = .bits n := by
      rcases ht with rfl | ⟨n, hn, rfl⟩; · exact Or.inl rfl
      · refine Or.inr ⟨n, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd rfl h64
    cases r with
    | reg x =>
      apply armFallsTo_of_wp; refine armWp_mono (armCanonAbiXReg_wp s htS hh) ?_
      rintro _ ⟨s'', rfl, hregs, hst, hd, hAbi⟩; refine ⟨⟨hAbi, hd⟩, armFrame_upd_regs2
        (armKeep_regs _ (fun _ => by rw [hregs]; exact Reg64s.SP_setXReg _ _ _) (fun y hy => by
          rw [hregs]
          exact Reg64s.getXReg_setXReg_of_ne _ _ _ _ (Ne.symm fun (e : y = x) => hy (by simp [e]))))
        (Or.inr hst)⟩
    | SP =>
      have hcan : armCanonAbi t .SP = (emitClean ([armMovToXI .X16 .SP] ++
          armCanonAbiXRegIns t .X16 ++ [armMovToSpI .X16]), maskNone) := by
        rcases htS with rfl | ⟨n, hn, rfl⟩; · rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
          have hc : (n == 8 || n == 16 || n == 32) = true := by
            rcases hn with rfl | rfl | rfl <;> decide
          simp [armCanonAbi, armCanonAbiIns, hc]
      apply armFallsTo_of_wp; rw [hcan]; dsimp only [Prod.fst, Prod.snd]
      simp only [emitClean_append]
      refine armWp_cons (armMovToX_wp .X16 .SP s) ?_; rintro _ rfl
      refine armWp_append (armCanonAbiXReg_wp _ htS (by simpa [get_wr_same] using hh)) ?_
      rintro s₂ ⟨s'', rfl, hregs, hst, hd, hAbi⟩
      refine armWp_mono (armMovToSp_wp .X16 s₂) ?_; rintro _ rfl
      refine ⟨⟨by simpa [get_sp] using hAbi, hd⟩, armFrame_upd_regs2
        (armKeep_regs _ (fun e => absurd List.mem_cons_self e) (fun y hy => by
          have hy16 : y ≠ .X16 := fun e => hy (by simp [e, armScratch])
          change s₂.regs.getXReg y = s.regs.getXReg y
          rw [hregs, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hy16.symm,
            Reg64s.getXReg_setXReg_of_ne _ _ _ _ hy16.symm])) (Or.inr hst)⟩

private theorem armCall_spec {h : Host} {k : Nat} {sym : Sym} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop} (hc : [armCallD sym].IsInfixAt Host.prog k)
    (hmem : s.dmem =⋆ region (get s .SP - 0#64) 0 ⋆ G)
    (hk : ∀ s' : MachineData, get s' .SP = get s .SP - 0#64 →
      armMach.Frame armCondReads s s' (.SP :: [.reg .X30] ++ armScratch) [] maskAll →
      get s' (.reg .X30) = (Host.addrOf (k + 1)).toBitVec → (s'.dmem =⋆ region (get s' .SP) 0 ⋆ G) →
      Eventually (step1 Host.exe) post ⟨s', hostLabel h sym⟩) : armMach.Run h k s post := by
  letI := h; refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [armCallD]; simp only [t_step_simp, Reg64s.setRegOrZr_reg64]
  rw [show BitVec.ofInt 64 (Host.addrOf (k + 1)).toInt = (Host.addrOf (k + 1)).toBitVec by
    rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]]
  refine hk (wr s .X30 (Host.addrOf (k + 1)).toBitVec) (by simp [get_sp]) ?_
    (get_wr_same _ _ _) (by simpa [get_sp] using hmem)
  exact armFrame_upd_regs (armKeep_regs _ (fun _ => rfl) (fun y hy =>
    Reg64s.getXReg_setXReg_of_ne _ _ _ _ (fun e => hy (by simp [e])))) (Or.inl rfl)

private theorem armExitJmp_spec {h : Host} {k : Nat} {sym : Sym} {s : MachineData}
    {post : MachineState → Prop} (hc : [armJmpD sym].IsInfixAt Host.prog k)
    (hk : ∀ s' : MachineData, armMach.Frame armCondReads s s' armScratch [] maskNone →
      s'.dmem = s.dmem → Eventually (step1 Host.exe) post ⟨s', hostLabel h sym⟩) :
    armMach.Run h k s post := by
  letI := h; refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [armJmpD]; simp only [t_step_simp]
  exact hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl

private theorem armRet_spec {h : Host} {k : Nat} {s : MachineData} {ra : Int64}
    {post : MachineState → Prop} (hc : [armRetD].IsInfixAt Host.prog k)
    (hra : get s (.reg .X30) = ra.toBitVec) (hk : ∀ s' : MachineData,
      armMach.KeepsGpr s s' (.SP :: armScratch) → armMach.KeepsVec s s' [] →
      get s' .SP = get s .SP + 0#64 → s'.dmem = s.dmem →
      Eventually (step1 Host.exe) post ⟨s', ra⟩) : armMach.Run h k s post := by
  letI := h; refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [armRetD]; simp only [t_step_simp, Reg64s.getRegOrZr_reg64]
  rw [show Int64.ofInt (s.regs.getXReg .X30).toBitVec.signed = ra by
    rw [show (s.regs.getXReg .X30).toBitVec = ra.toBitVec from hra]
    simp [BitVec.signed, Int64.toInt_toBitVec, Int64.ofInt_toInt]]
  exact hk s (fun _ _ => rfl) (fun v => v.elim) (by simp) rfl

theorem armSymAddrReg_spec {h : Host} {k : Nat} {sym : Sym} {rd : Reg} {s : MachineData}
    {post : MachineState → Prop} (hrd : rd ≠ armFrame.sp ∧ rd ∉ armFrame.scratch) :
    armMach.FallsTo armCondReads h k (armSymAddrReg sym rd) (rd :: armScratch) [] maskNone s
      (fun s' => armMach.getGpr s' rd = (armMach.labelAddr h sym).toBitVec ∧ s'.dmem = s.dmem)
      post := by
  cases rd with
  | SP => exact absurd rfl hrd.1
  | reg x =>
    exact Machine.FallsTo.weaken (armSymAddr_spec (h := h) (k := k) (d := x) (sym := sym))
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact List.mem_cons_self)
      (fun _ hv => False.elim (List.not_mem_nil hv)) rfl

theorem armCallReg_spec {h : Host} {k : Nat} {r : Reg} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hr : r ∈ armFrame.allocatable)
    (hc : (armCallReg r).IsInfixAt Host.prog k)
    (hmem : s.dmem =⋆ region (get s .SP - 0#64) 0 ⋆ G)
    (hk : ∀ s' : MachineData,
      get s' .SP = get s .SP - 0#64 →
      armMach.Frame armCondReads s s' (.SP :: [.reg .X30] ++ armScratch) [] maskAll →
      get s' (.reg .X30) = (Host.addrOf (k + (armCallReg r).length)).toBitVec →
      (s'.dmem =⋆ region (get s' .SP) 0 ⋆ G) →
      Eventually (step1 Host.exe) post ⟨s', Int64.ofBitVec (get s r)⟩) :
    armMach.Run h k s post := by
  cases r with
  | SP => simp at hr
  | reg x =>
    letI := h
    refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
    simp only [t_step_simp, Reg64s.setRegOrZr_reg64, getRegOrZr_zr, RegWidth.bits,
      MemWidth.bits, BitVec.setWidth_eq]
    have hra : BitVec.ofInt 64 (Host.addrOf (k + 1)).toInt =
        (Host.addrOf (k + 1)).toBitVec := by
      rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
    have hpc : Int64.ofInt (s.regs.getXReg x).toBitVec.signed =
        Int64.ofBitVec (s.regs.getXReg x).toBitVec := by
      rw [← Int64.toBitVec_ofBitVec (s.regs.getXReg x).toBitVec]
      simp [BitVec.signed]
    rw [hra, hpc]
    refine hk (wr s .X30 (Host.addrOf (k + 1)).toBitVec) (by simp [get_sp]) ?_
      (get_wr_same _ _ _) (by simpa [get_sp] using hmem)
    refine armFrame_upd_regs (armKeep_regs _ (fun _ => rfl) (fun y hy => ?_)) (Or.inl rfl)
    have hy30 : y ≠ .X30 := fun e => hy (by simp [e])
    exact Reg64s.getXReg_setXReg_of_ne _ _ _ _ hy30.symm

theorem armJmpReg_spec {h : Host} {k : Nat} {r : Reg} {s : MachineData}
    {post : MachineState → Prop}
    (hr : r ∈ armFrame.allocatable)
    (hc : (armJmpReg r).IsInfixAt Host.prog k)
    (hk : ∀ s' : MachineData,
      armMach.Frame armCondReads s s' armScratch [] maskNone → s'.dmem = s.dmem →
      Eventually (step1 Host.exe) post ⟨s', Int64.ofBitVec (get s r)⟩) :
    armMach.Run h k s post := by
  cases r with
  | SP => simp at hr
  | reg x =>
    letI := h
    refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
    simp only [t_step_simp, getRegOrZr_zr, RegWidth.bits, MemWidth.bits,
      BitVec.setWidth_eq]
    have hpc : Int64.ofInt (s.regs.getXReg x).toBitVec.signed =
        Int64.ofBitVec (s.regs.getXReg x).toBitVec := by
      rw [← Int64.toBitVec_ofBitVec (s.regs.getXReg x).toBitVec]
      simp [BitVec.signed]
    rw [hpc]
    exact hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl

/-! ## 5. `armFrameSpec : FrameTarget armMach armFrame armCondReads` -/

private theorem armCsRegs_ok {saved : List Reg} (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    ∀ r ∈ saved ++ [.reg .X30], r ≠ .SP ∧ r ∉ armScratch := fun r hr => by
  rcases List.mem_append.mp hr with hs | hx
  · have hcs := hsub r hs
    refine ⟨fun e => by subst e; simp at hcs, fun hsc => ?_⟩
    simp only [armScratch, List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl <;> simp at hcs
  · simp only [List.mem_singleton] at hx; subst hx; exact ⟨by decide, by simp [armScratch]⟩

private theorem armLeaveFrame_upd {saved : List Reg} {s s' : MachineData}
    (hx' : ∀ x, .reg x ∉ saved ++ [.reg .X30] → x ≠ .X16 → x ≠ .X17 →
      get s' (.reg x) = get s (.reg x))
    (hst' : s'.status = s.status) :
    armMach.Frame armCondReads s s'
      (saved ++ (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch)) [] maskNone :=
  armFrame_upd_regs2 (fun r hr => by
    cases r with
    | SP => exact absurd (List.mem_append_right _ List.mem_cons_self) hr
    | reg x =>
      have hnr : .reg x ∉ saved ++ [.reg .X30] := fun hm => by
        rcases List.mem_append.mp hm with hs | hx
        · exact hr (List.mem_append_left _ hs)
        · simp only [List.mem_singleton] at hx; cases hx
          exact hr (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)))
      have h16 : x ≠ .X16 := fun e => by
        subst e; exact hr (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (by simp [armScratch]))))
      have h17 : x ≠ .X17 := fun e => by
        subst e; exact hr (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (by simp [armScratch]))))
      exact hx' x hnr h16 h17) (Or.inr hst')

private theorem armEnterFn_spec {h : Host} {k nslots : Nat} {saved : List Reg}
    {s : MachineData} {ra : Int64} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hra : armFramePreds.raReg s ra) (hsp : armFramePreds.spEntry (get s .SP))
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved)
    (hF : armFrameSize (nslots + saved.length) ≤ 2 ^ 64)
    (hm : s.dmem =⋆ armFramePreds.RetAddr (get s .SP) ra ⋆
      region (get s .SP - BitVec.ofNat 64 (armFrameSize (nslots + saved.length)))
        (armFrameSize (nslots + saved.length)) ⋆ G) :
    armMach.FallsTo armCondReads h k (armEnterFn nslots saved).1
      (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) [] (armEnterFn nslots saved).2 s
      (fun s' => get s' .SP =
          get s .SP - BitVec.ofNat 64 (armFrameSize (nslots + saved.length)) ∧
        (s'.dmem =⋆ region (get s' .SP) (8 * nslots) ⋆
          armFramePreds.CsFrame (get s .SP) ra nslots (saved.map (get s)) ⋆ G)) post := by
  letI := h
  let tot := nslots + saved.length
  let sz := armFrameSize tot
  let sp' := get s .SP - BitVec.ofNat 64 sz
  let regs : List Reg := saved ++ [.reg .X30]
  have htot_eq : tot = nslots + saved.length := rfl
  have hF_sz : sz ≤ 2 ^ 64 := hF
  have hge : 8 * tot + 8 ≤ sz := armFrameSize_ge tot
  have hsp'_al : sp'.toNat % 16 = 0 := aligned16_sub hsp (armFrameSize_mod tot)
  have hreg_val : ∀ r : XReg, s.regs.getRegOrZr64 (.reg r) = get s (.reg r) := fun _ => rfl
  have hregs_ok : ∀ r ∈ regs, r ≠ .SP ∧ r ∉ armScratch := armCsRegs_ok hsub
  have hregs_ns : ∀ r ∈ regs, r ∉ armScratch := fun r hr => (hregs_ok r hr).2
  have hreg_all : s.dmem =⋆ region sp' (8 * nslots) ⋆
      region (sp' + BitVec.ofNat 64 (8 * nslots)) (8 * regs.length) ⋆
      region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G := by
    dsimp only [armFramePreds] at hm
    rw [region_zero, emp_sep] at hm
    have hm1 : s.dmem =⋆ region sp' sz ⋆ G := hm
    have hsplit1 : region sp' sz =
        (region sp' (8 * tot + 8) ⋆
          region (sp' + BitVec.ofNat 64 (8 * tot + 8)) (sz - (8 * tot + 8))) := by
      have hs := region_split (a := sp') (n1 := 8 * tot + 8) (n2 := sz - (8 * tot + 8)) (by omega)
      rwa [Nat.add_sub_of_le hge] at hs
    have hsplit2 : region sp' (8 * tot + 8) =
        (region sp' (8 * nslots) ⋆
          region (sp' + BitVec.ofNat 64 (8 * nslots)) (8 * regs.length)) := by
      have hrl : 8 * regs.length = 8 * saved.length + 8 := by simp [regs]; omega
      have hs := region_split (a := sp') (n1 := 8 * nslots) (n2 := 8 * regs.length) (by omega)
      have he : 8 * nslots + 8 * regs.length = 8 * tot + 8 := by omega
      rwa [he] at hs
    rw [hsplit1, hsplit2] at hm1
    have hadd : sp' + BitVec.ofNat 64 (8 * tot + 8) = sp' + BitVec.ofNat 64 (8 * tot) + 8#64 := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have hsub' : sz - (8 * tot + 8) = sz - 8 * tot - 8 := by omega
    rw [hadd, hsub'] at hm1
    exact sep_cast hm1 (by ac_rfl)
  have hfinish : ∀ s' : MachineData,
      s'.regs.SP = UInt64.ofBitVec sp' →
      (∀ x, x ≠ .X16 → x ≠ .X17 → s'.regs.getXReg x = s.regs.getXReg x) →
      s'.status = s.status →
      (region sp' (8 * nslots) ⋆
        array64 (sp' + BitVec.ofNat 64 (8 * nslots)) (regs.map (get s)) ⋆
        region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G) s'.dmem →
      (get s' .SP = sp' ∧
        (s'.dmem =⋆ region (get s' .SP) (8 * nslots) ⋆
          armFramePreds.CsFrame (get s .SP) ra nslots (saved.map (get s)) ⋆ G)) ∧
      armMach.Frame armCondReads s s' (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) []
        maskNone := fun s' hsp' hx' hst' hd' => by
    have hspEq : get s' .SP = sp' := by simp [get_sp, hsp']
    have harr : array64 (sp' + BitVec.ofNat 64 (8 * nslots)) (regs.map (get s)) =
        (array64 (sp' + BitVec.ofNat 64 (8 * nslots)) (saved.map (get s)) ⋆
          cell64 (sp' + BitVec.ofNat 64 (8 * tot)) ra.toBitVec) := by
      dsimp only [regs]
      rw [List.map_append, List.map_singleton, array64_append]
      simp only [List.length_map, array64_cons, array64_nil, sep_emp]
      rw [show get s (.reg .X30) = ra.toBitVec from hra]
      congr 2; dsimp only [tot]; rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [harr] at hd'
    refine ⟨⟨hspEq, ?_⟩, armFrame_upd_regs2 (armKeep_regs _ (fun e => absurd List.mem_cons_self e)
      (fun x hx => hx' x (fun e => hx (by simp [e, armScratch]))
        (fun e => hx (by simp [e, armScratch])))) (Or.inr hst')⟩
    rw [hspEq]
    dsimp only [armFramePreds, sp', sz, tot] at hd' ⊢
    rw [List.length_map]
    exact sep_cast hd' (by ac_rfl)
  have hfb : _root_.Program.wp (emitClean (armSubSpIns sz ++ armSaveRegsIns nslots regs))
      (fun s' => (get s' .SP = sp' ∧
          (s'.dmem =⋆ region (get s' .SP) (8 * nslots) ⋆
            armFramePreds.CsFrame (get s .SP) ra nslots (saved.map (get s)) ⋆ G)) ∧
        armMach.Frame armCondReads s s' (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) []
          maskNone) (fun _ _ => False) s := by
    rw [emitClean_append]
    refine armWp_append (by simpa [armSubSp] using armSpOp_wp true sz s) ?_
    rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
    have hsp₁ : get s₁ .SP = sp' := by simp [get_sp, hsp1, sp']
    refine armWp_mono (armSaveRegs_wp nslots regs s₁
      (R := region sp' (8 * nslots) ⋆
        region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
      (by simp only [regs, List.length_append, List.length_singleton]; omega)
      hregs_ns (hsp₁ ▸ hsp'_al)
      (by rw [hsp₁, hd1]; exact sep_cast hreg_all (by ac_rfl))) ?_
    rintro s' ⟨hsp2, hx2, hst2, hd2⟩
    have hmap : regs.map (get s₁) = regs.map (get s) := List.map_congr_left fun r hr => by
      cases r with
      | SP => exact absurd rfl (hregs_ok .SP hr).1
      | reg x =>
        have h16 : x ≠ .X16 := fun e => (hregs_ok (.reg x) hr).2 (by simp [e, armScratch])
        simp [get_reg, hx1 x h16]
    rw [hsp₁, hmap] at hd2
    exact hfinish s' (hsp2.trans hsp1)
      (fun x h16 h17 => (hx2 x h16 h17).trans (hx1 x h16))
      (hst2.trans hst1) (sep_cast hd2 (by ac_rfl))
  apply armFallsTo_of_wp
  dsimp only [armEnterFn, armEnterFnIns]
  change _root_.Program.wp (emitClean (if nslots == 0 && armFitsPairOff sz then
    match regs with
    | [.reg r1] => [armStpPreSpI (.reg r1) .XZR sz]
    | .reg r1 :: .reg r2 :: rest => armStpPreSpI (.reg r1) (.reg r2) sz :: armSaveRegsIns 2 rest
    | _ => armSubSpIns sz ++ armSaveRegsIns nslots regs
  else if nslots == 1 && saved.length % 2 == 0 && armFitsPairOff sz then
    match regs with
    | .reg r1 :: rest => armStpPreSpI .XZR (.reg r1) sz :: armSaveRegsIns 2 rest
    | _ => armSubSpIns sz ++ armSaveRegsIns nslots regs
  else armSubSpIns sz ++ armSaveRegsIns nslots regs)) _ _ _
  split
  · rename_i hc1
    have hns0 : nslots = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hc1; exact hc1.1
    generalize hregs : regs = rs
    cases rs with
    | nil => simp [regs] at hregs
    | cons a as =>
      cases a with
      | SP => exact absurd rfl (hregs_ok .SP (by rw [hregs]; exact List.mem_cons_self)).1
      | reg r1 =>
        cases as with
        | nil =>
          have hlen1 : saved.length = 0 := by
            have h := congrArg List.length hregs
            simp only [regs, List.length_append, List.length_singleton] at h; omega
          have htot0 : tot = 0 := by omega
          have hsz16 : sz = 16 := by dsimp only [sz, armFrameSize]; rw [htot0]
          have hpad : sz - 8 * tot - 8 = 8 := by omega
          have hm0 : (region sp' 8 ⋆ (region (sp' + 8#64) 8 ⋆ G)) s.dmem := by
            have h1 := hreg_all
            rw [hpad, hregs, hns0, htot0] at h1
            simp only [Nat.mul_zero, region_zero, emp_sep, BitVec.add_zero,
              List.length_singleton, Nat.mul_one] at h1
            exact sep_cast h1 (by ac_rfl)
          simp only [emitClean, List.map_cons, List.map_nil]
          refine armWp_mono (armStpPreSp_wp (.reg r1) .XZR sz s hsp hm0) ?_
          rintro s' ⟨hsp', hx', hst', hd'⟩
          rw [hreg_val] at hd'
          have hd'' : (cell64 sp' (get s (.reg r1)) ⋆ (region (sp' + 8#64) 8 ⋆ G)) s'.dmem :=
            sep_mono_r (fun _ hm => sep_mono (fun _ => cell64_region) hm) hd'
          refine hfinish s' hsp' (fun x _ _ => hx' x) hst' ?_
          rw [hpad, hregs, hns0, htot0]
          simp only [Nat.mul_zero, region_zero, emp_sep, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
            List.map_cons, List.map_nil, array64_cons, array64_nil, sep_emp]
          exact sep_cast hd'' (by ac_rfl)
        | cons b rest =>
          cases b with
          | SP =>
            exact absurd rfl
              (hregs_ok .SP (by rw [hregs]; exact List.mem_cons_of_mem _ List.mem_cons_self)).1
          | reg r2 =>
            have hrl : rest.length + 2 = regs.length := by
              have := congrArg List.length hregs; simp at this; omega
            have hrest_ns : ∀ r ∈ rest, r ∉ armScratch := fun r hr =>
              hregs_ns r (by rw [hregs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
            have hlen_bd : 8 * regs.length ≤ 2 ^ 64 := by
              simp only [regs, List.length_append, List.length_singleton]; omega
            have hsplitR : region sp' (8 * regs.length) =
                (region sp' 8 ⋆ (region (sp' + 8#64) 8 ⋆
                  region (sp' + 16#64) (8 * rest.length))) := by
              have hlenR : 8 * regs.length = 8 + (8 + 8 * rest.length) := by omega
              rw [hlenR, region_split (by omega), region_split (by omega), BitVec.add_assoc]; rfl
            have hm0 : (region sp' 8 ⋆ (region (sp' + 8#64) 8 ⋆
                (region (sp' + 16#64) (8 * rest.length) ⋆
                  region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)))
                s.dmem := by
              have h1 := hreg_all
              rw [hns0, Nat.mul_zero, region_zero, emp_sep,
                show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hsplitR] at h1
              exact sep_cast h1 (by ac_rfl)
            simp only [emitClean, List.map_cons]
            refine armWp_cons (armStpPreSp_wp (.reg r1) (.reg r2) sz s hsp hm0) ?_
            rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
            rw [hreg_val, hreg_val] at hd1
            have hsp₁ : get s₁ .SP = sp' := by simp [get_sp, hsp1, sp']
            refine armWp_mono (armSaveRegs_wp 2 rest s₁
              (R := cell64 sp' (get s (.reg r1)) ⋆ cell64 (sp' + 8#64) (get s (.reg r2)) ⋆
                region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
              (by omega) hrest_ns (hsp₁ ▸ hsp'_al)
              (by rw [hsp₁]; exact sep_cast hd1 (by dsimp only [sp']; ac_rfl))) ?_
            rintro s' ⟨hsp2, hx2, hst2, hd2⟩
            have hmap : rest.map (get s₁) = rest.map (get s) := List.map_congr_left fun r hr => by
              have hrok := hregs_ok r (by
                rw [hregs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
              cases r with
              | SP => exact absurd rfl hrok.1
              | reg x => simp [get_reg, hx1 x]
            rw [hsp₁, hmap] at hd2
            refine hfinish s' (hsp2.trans hsp1)
              (fun x h16 h17 => (hx2 x h16 h17).trans (hx1 x)) (hst2.trans hst1) ?_
            rw [hregs, hns0]
            simp only [Nat.mul_zero, region_zero, emp_sep, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
              List.map_cons, array64_cons]
            have ha16 : sp' + 8#64 + 8#64 = sp' + 16#64 := by bv_omega
            rw [ha16]
            exact sep_cast hd2 (by ac_rfl)
  · split
    · rename_i _ hc2
      have hns1 : nslots = 1 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hc2; exact hc2.1.1
      generalize hregs : regs = rs
      cases rs with
      | nil => simp [regs] at hregs
      | cons a rest =>
        cases a with
        | SP => exact absurd rfl (hregs_ok .SP (by rw [hregs]; exact List.mem_cons_self)).1
        | reg r1 =>
          have hrl : rest.length + 1 = regs.length := by
            have := congrArg List.length hregs; simp at this; omega
          have hrest_ns : ∀ r ∈ rest, r ∉ armScratch := fun r hr =>
            hregs_ns r (by rw [hregs]; exact List.mem_cons_of_mem _ hr)
          have hlen_bd : 8 + 8 * regs.length ≤ 2 ^ 64 := by
            simp only [regs, List.length_append, List.length_singleton]; omega
          have hsplitR : region (sp' + 8#64) (8 * regs.length) =
              (region (sp' + 8#64) 8 ⋆ region (sp' + 16#64) (8 * rest.length)) := by
            have hlenR : 8 * regs.length = 8 + 8 * rest.length := by omega
            rw [hlenR, region_split (by omega)]
            have ha16 : sp' + 8#64 + 8#64 = sp' + 16#64 := by bv_omega
            rw [ha16]
          have hm0 : (region sp' 8 ⋆ (region (sp' + 8#64) 8 ⋆
              (region (sp' + 16#64) (8 * rest.length) ⋆
                region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)))
              s.dmem := by
            have h1 := hreg_all
            rw [hns1] at h1
            simp only [Nat.mul_one] at h1
            rw [hsplitR] at h1
            exact sep_cast h1 (by ac_rfl)
          simp only [emitClean, List.map_cons]
          refine armWp_cons (armStpPreSp_wp .XZR (.reg r1) sz s hsp hm0) ?_
          rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
          rw [hreg_val] at hd1
          have hsp₁ : get s₁ .SP = sp' := by simp [get_sp, hsp1, sp']
          have hd1' : (region (sp' + 16#64) (8 * rest.length) ⋆
              (region sp' 8 ⋆ cell64 (sp' + 8#64) (get s (.reg r1)) ⋆
                region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)) s₁.dmem :=
            sep_cast (sep_mono (fun _ => cell64_region) hd1) (by dsimp only [sp']; ac_rfl)
          refine armWp_mono (armSaveRegs_wp 2 rest s₁
            (R := region sp' 8 ⋆ cell64 (sp' + 8#64) (get s (.reg r1)) ⋆
              region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
            (by omega) hrest_ns (hsp₁ ▸ hsp'_al)
            (by rw [hsp₁]; exact hd1')) ?_
          rintro s' ⟨hsp2, hx2, hst2, hd2⟩
          have hmap : rest.map (get s₁) = rest.map (get s) := List.map_congr_left fun r hr => by
            have hrok := hregs_ok r (by rw [hregs]; exact List.mem_cons_of_mem _ hr)
            cases r with
            | SP => exact absurd rfl hrok.1
            | reg x => simp [get_reg, hx1 x]
          rw [hsp₁, hmap] at hd2
          refine hfinish s' (hsp2.trans hsp1)
            (fun x h16 h17 => (hx2 x h16 h17).trans (hx1 x)) (hst2.trans hst1) ?_
          rw [hregs, hns1]
          simp only [Nat.mul_one, BitVec.ofNat_eq_ofNat, List.map_cons, array64_cons]
          have ha16 : sp' + 8#64 + 8#64 = sp' + 16#64 := by bv_omega
          rw [ha16]
          exact sep_cast hd2 (by ac_rfl)
    · exact hfb

private theorem armLeaveFn_spec {h : Host} {k nslots : Nat} {saved : List Reg}
    {s₀ s : MachineData} {ra : Int64} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved)
    (hsp : armFramePreds.spOk (get s .SP))
    (hF : armFrameSize (nslots + saved.length) ≤ 2 ^ 64)
    (hm : s.dmem =⋆ region (get s .SP) (8 * nslots) ⋆
      armFramePreds.CsFrame
        (get s .SP + BitVec.ofNat 64 (armFrameSize (nslots + saved.length)))
        ra nslots (saved.map (get s₀)) ⋆ G) :
    armMach.FallsTo armCondReads h k (armLeaveFn nslots saved).1
      (saved ++ (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch)) []
      (armLeaveFn nslots saved).2 s
      (fun s' => get s' .SP =
          get s .SP + BitVec.ofNat 64 (armFrameSize (nslots + saved.length)) ∧
        armFramePreds.raReg s' ra ∧
        (∀ r ∈ saved, get s' r = get s₀ r) ∧
        (s'.dmem =⋆
          armFramePreds.RetAddr
            (get s .SP + BitVec.ofNat 64 (armFrameSize (nslots + saved.length))) ra ⋆
          region (get s .SP) (armFrameSize (nslots + saved.length)) ⋆ G)) post := by
  letI := h
  let tot := nslots + saved.length
  let sz := armFrameSize tot
  let regs : List Reg := saved ++ [.reg .X30]
  let s₀' : MachineData := wr s₀ .X30 ra.toBitVec
  have htot_eq : tot = nslots + saved.length := rfl
  have hF_sz : sz ≤ 2 ^ 64 := hF
  have hge : 8 * tot + 8 ≤ sz := armFrameSize_ge tot
  have hcs_ne30 : ∀ r ∈ saved, r ≠ .reg .X30 := fun r hr e => by
    subst e; have := hsub _ hr; simp at this
  have hregs_nd : regs.Nodup := List.nodup_append.mpr
    ⟨hnd, by simp, fun a ha b hb e => by
      simp only [List.mem_singleton] at hb; subst hb; exact hcs_ne30 a ha e⟩
  have hregs_ok : ∀ r ∈ regs, r ≠ .SP ∧ r ∉ armScratch := armCsRegs_ok hsub
  have hmap_s0 : regs.map (get s₀') = saved.map (get s₀) ++ [ra.toBitVec] := by
    dsimp only [regs]
    rw [List.map_append, List.map_singleton,
      List.map_congr_left fun r hr => get_wr_of_ne s₀ .X30 _ r (hcs_ne30 r hr)]
    simp [s₀', get_wr_same]
  have hm_all : (region (get s .SP) (8 * nslots) ⋆
      array64 (get s .SP + BitVec.ofNat 64 (8 * nslots)) (regs.map (get s₀')) ⋆
      region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G) s.dmem := by
    dsimp only [armFramePreds] at hm
    rw [List.length_map, BitVec.add_sub_cancel] at hm
    rw [hmap_s0, array64_append]
    simp only [List.length_map, array64_cons, array64_nil, sep_emp]
    have hadd : get s .SP + BitVec.ofNat 64 (8 * nslots) + BitVec.ofNat 64 (8 * saved.length) =
        get s .SP + BitVec.ofNat 64 (8 * tot) := by
      dsimp only [tot]; rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [hadd]
    dsimp only [tot, sz] at hm ⊢
    exact sep_cast hm (by ac_rfl)
  have hmem_back : (armFramePreds.RetAddr (get s .SP + BitVec.ofNat 64 sz) ra ⋆
      region (get s .SP) sz ⋆ G) s.dmem := by
    have hreg_arr : (region (get s .SP) (8 * nslots) ⋆
        region (get s .SP + BitVec.ofNat 64 (8 * nslots)) (8 * regs.length) ⋆
        region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G) s.dmem := by
      have hlen : (regs.map (get s₀')).length = regs.length := List.length_map _
      have hm1 : (array64 (get s .SP + BitVec.ofNat 64 (8 * nslots)) (regs.map (get s₀')) ⋆
          (region (get s .SP) (8 * nslots) ⋆
            region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)) s.dmem :=
        sep_cast hm_all (by ac_rfl)
      have hm2 := sep_mono
        (P' := region (get s .SP + BitVec.ofNat 64 (8 * nslots)) (8 * regs.length))
        (fun _ ha => by
          rw [← hlen]
          exact array64_region (by
            rw [hlen]; simp only [regs, List.length_append, List.length_singleton]; omega) ha) hm1
      exact sep_cast hm2 (by ac_rfl)
    have hsp1 : region (get s .SP) (8 * tot + 8) =
        (region (get s .SP) (8 * nslots) ⋆
          region (get s .SP + BitVec.ofNat 64 (8 * nslots)) (8 * regs.length)) := by
      have hrl : 8 * regs.length = 8 * saved.length + 8 := by simp [regs]; omega
      have hs := region_split (a := get s .SP) (n1 := 8 * nslots) (n2 := 8 * regs.length) (by omega)
      have he : 8 * nslots + 8 * regs.length = 8 * tot + 8 := by omega
      rwa [he] at hs
    have hsp2 : region (get s .SP) sz =
        (region (get s .SP) (8 * tot + 8) ⋆
          region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8)) := by
      have hs := region_split (a := get s .SP) (n1 := 8 * tot + 8)
        (n2 := sz - (8 * tot + 8)) (by omega)
      rw [Nat.add_sub_of_le hge] at hs
      have hadd : get s .SP + BitVec.ofNat 64 (8 * tot + 8) =
          get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64 := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
      have hsub' : sz - (8 * tot + 8) = sz - 8 * tot - 8 := by omega
      rwa [hadd, hsub'] at hs
    dsimp only [armFramePreds]
    rw [region_zero, emp_sep, hsp2, hsp1]
    exact sep_cast hreg_arr (by ac_rfl)
  have hfinish : ∀ s' : MachineData,
      s'.regs.SP = UInt64.ofBitVec (get s .SP + BitVec.ofNat 64 sz) →
      (∀ r ∈ regs, get s' r = get s₀' r) →
      (∀ x, .reg x ∉ regs → x ≠ .X16 → x ≠ .X17 → get s' (.reg x) = get s (.reg x)) →
      s'.status = s.status → s'.dmem = s.dmem →
      (get s' .SP = get s .SP + BitVec.ofNat 64 sz ∧ armFramePreds.raReg s' ra ∧
        (∀ r ∈ saved, get s' r = get s₀ r) ∧
        (s'.dmem =⋆ armFramePreds.RetAddr (get s .SP + BitVec.ofNat 64 sz) ra ⋆
          region (get s .SP) sz ⋆ G)) ∧
      armMach.Frame armCondReads s s'
        (saved ++ (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch)) [] maskNone :=
    fun s' hsp' hres hx' hst' hd' => by
      refine ⟨⟨by simp [get_sp, hsp'], ?_, fun r hr => ?_, by rw [hd']; exact hmem_back⟩,
        armLeaveFrame_upd hx' hst'⟩
      · have := hres (.reg .X30) (List.mem_append_right _ List.mem_cons_self)
        simpa [armFramePreds, s₀', get_wr_same] using this
      · rw [hres r (List.mem_append_left _ hr), get_wr_of_ne s₀ .X30 _ r (hcs_ne30 r hr)]
  have hfb : _root_.Program.wp (emitClean (armRestoreRegsIns nslots regs ++ armAddSpIns sz))
      (fun s' => (get s' .SP = get s .SP + BitVec.ofNat 64 sz ∧ armFramePreds.raReg s' ra ∧
          (∀ r ∈ saved, get s' r = get s₀ r) ∧
          (s'.dmem =⋆ armFramePreds.RetAddr (get s .SP + BitVec.ofNat 64 sz) ra ⋆
            region (get s .SP) sz ⋆ G)) ∧
        armMach.Frame armCondReads s s'
          (saved ++ (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch)) [] maskNone)
      (fun _ _ => False) s := by
    rw [emitClean_append]
    refine armWp_append (armRestoreRegs_wp nslots regs s₀' s hregs_nd hregs_ok hsp
      (R := region (get s .SP) (8 * nslots) ⋆
        region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
      (sep_cast hm_all (by ac_rfl))) ?_
    rintro s₁ ⟨hsp1, hres1, hx1, hst1, hd1⟩
    refine armWp_mono (by simpa [armAddSp] using armSpOp_wp false sz s₁) ?_
    rintro s' ⟨hsp2, hx2, hst2, hd2⟩
    refine hfinish s' (by rw [hsp2, hsp1]) (fun r hr => ?_) (fun x hnr h16 h17 => ?_)
      (hst2.trans hst1) (hd2.trans hd1)
    · cases r with
      | SP => exact absurd rfl (hregs_ok .SP hr).1
      | reg x =>
        have h16 : x ≠ .X16 := fun e => (hregs_ok (.reg x) hr).2 (by simp [e, armScratch])
        rw [get_reg, hx2 x h16, ← get_reg, hres1 (.reg x) hr]
    · rw [get_reg, hx2 x h16, ← get_reg, hx1 x hnr h16 h17]
  apply armFallsTo_of_wp
  dsimp only [armLeaveFn, armLeaveFnIns]
  change _root_.Program.wp (emitClean (if nslots == 0 && armFitsPairOff sz then
    match regs with
    | [.reg r1] => [armLdpPostSpI r1 .X16 sz]
    | .reg r1 :: .reg r2 :: rest => armRestoreRegsIns 2 rest ++ [armLdpPostSpI r1 r2 sz]
    | _ => armRestoreRegsIns nslots regs ++ armAddSpIns sz
  else if nslots == 1 && saved.length % 2 == 0 && armFitsPairOff sz then
    match regs with
    | .reg r1 :: rest => armRestoreRegsIns 2 rest ++ [armLdpPostSpI .X16 r1 sz]
    | _ => armRestoreRegsIns nslots regs ++ armAddSpIns sz
  else armRestoreRegsIns nslots regs ++ armAddSpIns sz)) _ _ _
  split
  · rename_i hc1
    have hns0 : nslots = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hc1; exact hc1.1
    generalize hregs : regs = rs
    cases rs with
    | nil => simp [regs] at hregs
    | cons a as =>
      cases a with
      | SP => exact absurd rfl (hregs_ok .SP (by rw [hregs]; exact List.mem_cons_self)).1
      | reg r1 =>
        cases as with
        | nil =>
          have hlen1 : saved.length = 0 := by
            have h := congrArg List.length hregs
            simp only [regs, List.length_append, List.length_singleton] at h; omega
          have htot0 : tot = 0 := by omega
          have hsz16 : sz = 16 := by dsimp only [sz, armFrameSize]; rw [htot0]
          have hpad : sz - 8 * tot - 8 = 8 := by omega
          have hm0 : (region (get s .SP + 8#64) 8 ⋆
              (cell64 (get s .SP) (get s₀' (.reg r1)) ⋆ G)) s.dmem := by
            have h1 := hm_all
            rw [hpad, hregs, hns0, htot0] at h1
            simp only [Nat.mul_zero, region_zero, emp_sep, BitVec.add_zero,
              List.map_cons, List.map_nil, array64_cons, array64_nil, sep_emp] at h1
            exact sep_cast h1 (by ac_rfl)
          obtain ⟨vpad, hvpad⟩ := region8_exists_cell64 hm0
          have hr1_16 : r1 ≠ .X16 := fun e =>
            (hregs_ok (.reg r1) (by rw [hregs]; exact List.mem_cons_self)).2
              (by simp [e, armScratch])
          simp only [emitClean, List.map_cons, List.map_nil]
          refine armWp_mono (armLdpPostSp_wp r1 .X16 sz (get s₀' (.reg r1)) vpad (R := G)
            s hr1_16 hsp (sep_cast hvpad (by ac_rfl))) ?_
          rintro s' ⟨hsp', hr1_eq, _, hx', hst', hd'⟩
          refine hfinish s' hsp' (fun r hr => ?_) (fun x hnr h16 _ => ?_) hst' hd'
          · rw [hregs, List.mem_singleton] at hr; subst hr; simp [get_reg, hr1_eq]
          · have hxr1 : x ≠ r1 := fun e => hnr (by rw [hregs, e]; exact List.mem_cons_self)
            simp [get_reg, hx' x hxr1 h16]
        | cons b rest =>
          cases b with
          | SP =>
            exact absurd rfl
              (hregs_ok .SP (by rw [hregs]; exact List.mem_cons_of_mem _ List.mem_cons_self)).1
          | reg r2 =>
            have hnd_r : (XRegOrSp.reg r1 :: XRegOrSp.reg r2 :: rest).Nodup := hregs ▸ hregs_nd
            have hr12 : r1 ≠ r2 := fun e => (List.nodup_cons.mp hnd_r).1 (by simp [e])
            have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_r).2).2
            have hok_rest : ∀ r ∈ rest, r ≠ .SP ∧ r ∉ armScratch := fun r hr =>
              hregs_ok r (by rw [hregs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
            have hr1_not_rest : .reg r1 ∉ rest := fun hm =>
              (List.nodup_cons.mp hnd_r).1 (List.mem_cons_of_mem _ hm)
            have hr2_not_rest : .reg r2 ∉ rest :=
              (List.nodup_cons.mp (List.nodup_cons.mp hnd_r).2).1
            have hm0 : (cell64 (get s .SP) (get s₀' (.reg r1)) ⋆
                (cell64 (get s .SP + 8#64) (get s₀' (.reg r2)) ⋆
                  (array64 (get s .SP + 16#64) (rest.map (get s₀')) ⋆
                    region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)))
                s.dmem := by
              have h1 := hm_all
              rw [hregs, hns0] at h1
              simp only [Nat.mul_zero, region_zero, emp_sep, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
                List.map_cons, array64_cons] at h1
              have ha16 : get s .SP + 8#64 + 8#64 = get s .SP + 16#64 := by bv_omega
              rw [ha16] at h1
              exact sep_cast h1 (by ac_rfl)
            rw [emitClean_append]
            refine armWp_append (armRestoreRegs_wp 2 rest s₀' s hnd_rest hok_rest hsp
              (R := cell64 (get s .SP) (get s₀' (.reg r1)) ⋆
                cell64 (get s .SP + 8#64) (get s₀' (.reg r2)) ⋆
                region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
              (sep_cast hm0 (by ac_rfl))) ?_
            rintro s₁ ⟨hsp1, hres1, hx1, hst1, hd1⟩
            simp only [emitClean, List.map_cons, List.map_nil]
            refine armWp_mono (armLdpPostSp_wp r1 r2 sz (get s₀' (.reg r1)) (get s₀' (.reg r2)) s₁
              hr12 (hsp1 ▸ hsp) (by rw [hsp1, hd1]; exact hm0)) ?_
            rintro s' ⟨hsp2, hr1_eq, hr2_eq, hx2, hst2, hd2⟩
            refine hfinish s' (by rw [hsp2, hsp1]) (fun r hr => ?_) (fun x hnr h16 h17 => ?_)
              (hst2.trans hst1) (hd2.trans hd1)
            · rw [hregs] at hr
              rcases List.mem_cons.mp hr with rfl | hr
              · simp [get_reg, hr1_eq]
              · rcases List.mem_cons.mp hr with rfl | hr
                · simp [get_reg, hr2_eq]
                · cases r with
                  | SP => exact absurd rfl (hok_rest .SP hr).1
                  | reg x =>
                    have hxr1 : x ≠ r1 := fun e => hr1_not_rest (e ▸ hr)
                    have hxr2 : x ≠ r2 := fun e => hr2_not_rest (e ▸ hr)
                    rw [get_reg, hx2 x hxr1 hxr2, ← get_reg, hres1 (.reg x) hr]
            · rw [hregs, List.mem_cons, List.mem_cons, not_or, not_or] at hnr
              have hxr1 : x ≠ r1 := fun e => hnr.1 (e ▸ rfl)
              have hxr2 : x ≠ r2 := fun e => hnr.2.1 (e ▸ rfl)
              rw [get_reg, hx2 x hxr1 hxr2, ← get_reg, hx1 x hnr.2.2 h16 h17]
  · split
    · rename_i _ hc2
      have hns1 : nslots = 1 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hc2; exact hc2.1.1
      generalize hregs : regs = rs
      cases rs with
      | nil => simp [regs] at hregs
      | cons a rest =>
        cases a with
        | SP => exact absurd rfl (hregs_ok .SP (by rw [hregs]; exact List.mem_cons_self)).1
        | reg r1 =>
          have hnd_r : (XRegOrSp.reg r1 :: rest).Nodup := hregs ▸ hregs_nd
          have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd_r).2
          have hok_rest : ∀ r ∈ rest, r ≠ .SP ∧ r ∉ armScratch := fun r hr =>
            hregs_ok r (by rw [hregs]; exact List.mem_cons_of_mem _ hr)
          have hr1_not_rest : .reg r1 ∉ rest := (List.nodup_cons.mp hnd_r).1
          have hr1_16 : .X16 ≠ r1 := fun e =>
            (hregs_ok (.reg r1) (by rw [hregs]; exact List.mem_cons_self)).2
              (by rw [← e]; simp [armScratch])
          have hm0 : (region (get s .SP) 8 ⋆
              (cell64 (get s .SP + 8#64) (get s₀' (.reg r1)) ⋆
                (array64 (get s .SP + 16#64) (rest.map (get s₀')) ⋆
                  region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)))
              s.dmem := by
            have h1 := hm_all
            rw [hregs, hns1] at h1
            simp only [Nat.mul_one, BitVec.ofNat_eq_ofNat, List.map_cons, array64_cons] at h1
            have ha16 : get s .SP + 8#64 + 8#64 = get s .SP + 16#64 := by bv_omega
            rw [ha16] at h1
            exact sep_cast h1 (by ac_rfl)
          obtain ⟨v0, hv0⟩ := region8_exists_cell64 hm0
          rw [emitClean_append]
          refine armWp_append (armRestoreRegs_wp 2 rest s₀' s hnd_rest hok_rest hsp
            (R := cell64 (get s .SP) v0 ⋆ cell64 (get s .SP + 8#64) (get s₀' (.reg r1)) ⋆
              region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
            (sep_cast hv0 (by ac_rfl))) ?_
          rintro s₁ ⟨hsp1, hres1, hx1, hst1, hd1⟩
          simp only [emitClean, List.map_cons, List.map_nil]
          refine armWp_mono (armLdpPostSp_wp .X16 r1 sz v0 (get s₀' (.reg r1)) s₁
            hr1_16 (hsp1 ▸ hsp) (by rw [hsp1, hd1]; exact hv0)) ?_
          rintro s' ⟨hsp2, _, hr1_eq, hx2, hst2, hd2⟩
          refine hfinish s' (by rw [hsp2, hsp1]) (fun r hr => ?_) (fun x hnr h16 h17 => ?_)
            (hst2.trans hst1) (hd2.trans hd1)
          · rw [hregs] at hr
            rcases List.mem_cons.mp hr with rfl | hr
            · simp [get_reg, hr1_eq]
            · cases r with
              | SP => exact absurd rfl (hok_rest .SP hr).1
              | reg x =>
                have hx16 : x ≠ .X16 := fun e => (hok_rest (.reg x) hr).2 (by simp [e, armScratch])
                have hxr1 : x ≠ r1 := fun e => hr1_not_rest (e ▸ hr)
                rw [get_reg, hx2 x hx16 hxr1, ← get_reg, hres1 (.reg x) hr]
          · rw [hregs, List.mem_cons, not_or] at hnr
            have hxr1 : x ≠ r1 := fun e => hnr.1 (e ▸ rfl)
            rw [get_reg, hx2 x h16 hxr1, ← get_reg, hx1 x hnr.2 h16 h17]
    · exact hfb

theorem armSlotStAt_spec {h : Host} {k savedLen i : Nat} {r : Reg} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hr : r ∉ armScratch) (hsp : (get s .SP).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      region (get s .SP + BitVec.ofNat 64 (8 * (armFusedSlotBase savedLen + i))) 8 ⋆ G) :
    armMach.FallsTo armCondReads h k (armSlotStAt savedLen i r) armScratch [] maskNone s
      (fun s' => s'.dmem =⋆
        cell64 (get s .SP + BitVec.ofNat 64 (8 * (armFusedSlotBase savedLen + i))) (get s r) ⋆ G)
      post :=
  armSlotSt_spec hr hsp hmem

theorem armSlotLdAt_spec {h : Host} {k savedLen i : Nat} {rd : Reg} {v : BitVec 64}
    {s : MachineData} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hrd : rd ∉ armScratch) (hsp : (get s .SP).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      cell64 (get s .SP + BitVec.ofNat 64 (8 * (armFusedSlotBase savedLen + i))) v ⋆ G) :
    armMach.FallsTo armCondReads h k (armSlotLdAt savedLen rd i) (rd :: armScratch) [] maskNone s
      (fun s' => get s' rd = v ∧ s'.dmem = s.dmem) post :=
  armSlotLd_spec hrd hsp hmem

theorem armEnterFnFused_spec {h : Host} {k nslots : Nat} {saved : List Reg}
    {s : MachineData} {ra : Int64} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hra : armFramePreds.raReg s ra) (hsp : armFramePreds.spEntry (get s .SP))
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved)
    (hF : armFrameSize (nslots + saved.length) ≤ 2 ^ 64)
    (hm : s.dmem =⋆ armFramePreds.RetAddr (get s .SP) ra ⋆
      region (get s .SP - BitVec.ofNat 64 (armFrameSize (nslots + saved.length)))
        (armFrameSize (nslots + saved.length)) ⋆ G) :
    armMach.FallsTo armCondReads h k (armEnterFnFused nslots saved).1
      (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) [] (armEnterFnFused nslots saved).2 s
      (fun s' => get s' .SP =
          get s .SP - BitVec.ofNat 64 (armFrameSize (nslots + saved.length)) ∧
        (s'.dmem =⋆
          region (get s' .SP + BitVec.ofNat 64 (8 * armFusedSlotBase saved.length)) (8 * nslots) ⋆
          armCsFrameFused (get s .SP) ra nslots (saved.map (get s)) ⋆ G)) post := by
  letI := h
  let tot := nslots + saved.length
  let sz := armFrameSize tot
  let sp' := get s .SP - BitVec.ofNat 64 sz
  let regs : List Reg := saved ++ [.reg .X30]
  have htot_eq : tot = nslots + saved.length := rfl
  have hF_sz : sz ≤ 2 ^ 64 := hF
  have hge : 8 * tot + 8 ≤ sz := armFrameSize_ge tot
  have hsp'_al : sp'.toNat % 16 = 0 := aligned16_sub hsp (armFrameSize_mod tot)
  have hreg_val : ∀ r : XReg, s.regs.getRegOrZr64 (.reg r) = get s (.reg r) := fun _ => rfl
  have hregs_len : regs.length = armFusedSlotBase saved.length := by
    simp [regs, armFusedSlotBase]
  have hregs_ok : ∀ r ∈ regs, r ≠ .SP ∧ r ∉ armScratch := armCsRegs_ok hsub
  have hregs_ns : ∀ r ∈ regs, r ∉ armScratch := fun r hr => (hregs_ok r hr).2
  have hreg_all : s.dmem =⋆ region sp' (8 * regs.length) ⋆
      region (sp' + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
      region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G := by
    dsimp only [armFramePreds] at hm; rw [region_zero, emp_sep] at hm
    have hm1 : s.dmem =⋆ region sp' sz ⋆ G := hm
    have hsplit1 : region sp' sz = (region sp' (8 * tot + 8) ⋆
        region (sp' + BitVec.ofNat 64 (8 * tot + 8)) (sz - (8 * tot + 8))) := by
      have hs := region_split (a := sp') (n1 := 8 * tot + 8) (n2 := sz - (8 * tot + 8)) (by omega)
      rwa [Nat.add_sub_of_le hge] at hs
    have hsplit2 : region sp' (8 * tot + 8) = (region sp' (8 * regs.length) ⋆
        region (sp' + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots)) := by
      have hrl : 8 * regs.length = 8 * saved.length + 8 := by simp [regs]; omega
      have hs := region_split (a := sp') (n1 := 8 * regs.length) (n2 := 8 * nslots) (by omega)
      rwa [show 8 * regs.length + 8 * nslots = 8 * tot + 8 by omega] at hs
    rw [hsplit1, hsplit2] at hm1
    rw [show sp' + BitVec.ofNat 64 (8 * tot + 8) = sp' + BitVec.ofNat 64 (8 * tot) + 8#64 by
      rw [BitVec.ofNat_add, BitVec.add_assoc],
      show sz - (8 * tot + 8) = sz - 8 * tot - 8 by omega] at hm1
    exact sep_cast hm1 (by ac_rfl)
  have hfinish : ∀ s' : MachineData,
      s'.regs.SP = UInt64.ofBitVec sp' →
      (∀ x, x ≠ .X16 → x ≠ .X17 → s'.regs.getXReg x = s.regs.getXReg x) →
      s'.status = s.status →
      (array64 sp' (regs.map (get s)) ⋆
        region (sp' + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
        region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G) s'.dmem →
      (get s' .SP = sp' ∧
        (s'.dmem =⋆
          region (get s' .SP + BitVec.ofNat 64 (8 * armFusedSlotBase saved.length)) (8 * nslots) ⋆
          armCsFrameFused (get s .SP) ra nslots (saved.map (get s)) ⋆ G)) ∧
      armMach.Frame armCondReads s s' (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) []
        maskNone := fun s' hsp' hx' hst' hd' => by
    have hspEq : get s' .SP = sp' := by simp [get_sp, hsp']
    have harr : array64 sp' (regs.map (get s)) =
        (array64 sp' (saved.map (get s)) ⋆
          cell64 (sp' + BitVec.ofNat 64 (8 * saved.length)) ra.toBitVec) := by
      dsimp only [regs]
      rw [List.map_append, List.map_singleton, array64_append]
      simp only [List.length_map, array64_cons, array64_nil, sep_emp]
      rw [show get s (.reg .X30) = ra.toBitVec from hra]
    rw [harr, hregs_len] at hd'
    refine ⟨⟨hspEq, ?_⟩, armFrame_upd_regs2 (armKeep_regs _ (fun e => absurd List.mem_cons_self e)
      (fun x hx => hx' x (fun e => hx (by simp [e, armScratch]))
        (fun e => hx (by simp [e, armScratch])))) (Or.inr hst')⟩
    rw [hspEq]; dsimp only [armCsFrameFused, sp', sz, tot] at hd' ⊢
    rw [List.length_map]; exact sep_cast hd' (by ac_rfl)
  have hfb : _root_.Program.wp (emitClean (armSubSpIns sz ++ armSaveRegsIns 0 regs))
      (fun s' => (get s' .SP = sp' ∧
          (s'.dmem =⋆ region (get s' .SP + BitVec.ofNat 64 (8 * armFusedSlotBase saved.length))
              (8 * nslots) ⋆ armCsFrameFused (get s .SP) ra nslots (saved.map (get s)) ⋆ G)) ∧
        armMach.Frame armCondReads s s' (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) []
          maskNone) (fun _ _ => False) s := by
    rw [emitClean_append]
    refine armWp_append (by simpa [armSubSp] using armSpOp_wp true sz s) ?_
    rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
    have hsp₁ : get s₁ .SP = sp' := by simp [get_sp, hsp1, sp']
    have hsp0 : get s₁ .SP + BitVec.ofNat 64 (8 * 0) = sp' := by rw [hsp₁]; simp
    refine armWp_mono (armSaveRegs_wp 0 regs s₁
      (R := region (sp' + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
        region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
      (by simp only [regs, List.length_append, List.length_singleton]; omega)
      hregs_ns (hsp₁ ▸ hsp'_al) (by rw [hsp0, hd1]; exact sep_cast hreg_all (by ac_rfl))) ?_
    rintro s' ⟨hsp2, hx2, hst2, hd2⟩
    have hmap : regs.map (get s₁) = regs.map (get s) := List.map_congr_left fun r hr => by
      cases r with
      | SP => exact absurd rfl (hregs_ok .SP hr).1
      | reg x =>
        simp [get_reg, hx1 x (fun e => (hregs_ok (.reg x) hr).2 (by simp [e, armScratch]))]
    rw [hsp0, hmap] at hd2
    exact hfinish s' (hsp2.trans hsp1) (fun x a b => (hx2 x a b).trans (hx1 x a))
      (hst2.trans hst1) (sep_cast hd2 (by ac_rfl))
  apply armFallsTo_of_wp
  dsimp only [armEnterFnFused, armEnterFnFusedIns]
  change _root_.Program.wp (emitClean (if armFitsPairOff sz then
    match regs with
    | [.reg r1] => [armStpPreSpI (.reg r1) .XZR sz]
    | .reg r1 :: .reg r2 :: rest => armStpPreSpI (.reg r1) (.reg r2) sz :: armSaveRegsIns 2 rest
    | _ => armSubSpIns sz ++ armSaveRegsIns 0 regs
  else armSubSpIns sz ++ armSaveRegsIns 0 regs)) _ _ _
  split
  · generalize hregs : regs = rs
    cases rs with
    | nil => simp [regs] at hregs
    | cons a as =>
      cases a with
      | SP => exact absurd rfl (hregs_ok .SP (by rw [hregs]; exact List.mem_cons_self)).1
      | reg r1 =>
        cases as with
        | nil =>
          have hlen1 : saved.length = 0 := by
            have h := congrArg List.length hregs
            simp only [regs, List.length_append, List.length_singleton] at h; omega
          rcases Nat.eq_zero_or_pos nslots with hns | hpos
          · have htot0 : tot = 0 := by omega
            have hpad : sz - 8 * tot - 8 = 8 := by
              dsimp only [sz, armFrameSize]; rw [htot0]
            have hm0 : (region sp' 8 ⋆ (region (sp' + 8#64) 8 ⋆ G)) s.dmem := by
              have h1 := hreg_all
              rw [hpad, hregs, hns, htot0] at h1
              simp only [Nat.mul_zero, region_zero, BitVec.add_zero,
                List.length_singleton, Nat.mul_one, sep_emp] at h1
              exact sep_cast h1 (by ac_rfl)
            simp only [emitClean, List.map_cons, List.map_nil]
            refine armWp_mono (armStpPreSp_wp (.reg r1) .XZR sz s hsp hm0) ?_
            rintro s' ⟨hsp', hx', hst', hd'⟩
            rw [hreg_val] at hd'
            have hd'' : (cell64 sp' (get s (.reg r1)) ⋆ (region (sp' + 8#64) 8 ⋆ G)) s'.dmem :=
              sep_mono_r (fun _ hm => sep_mono (fun _ => cell64_region) hm) hd'
            refine hfinish s' hsp' (fun x _ _ => hx' x) hst' ?_
            rw [hpad, hregs, hns, htot0]
            simp only [Nat.mul_zero, region_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
              List.map_cons, List.map_nil, array64_cons, array64_nil, sep_emp,
              List.length_singleton, Nat.mul_one]
            exact sep_cast hd'' (by ac_rfl)
          · obtain ⟨n', hns⟩ : ∃ n', nslots = n' + 1 := ⟨nslots - 1, by omega⟩
            have hsplitS : region (sp' + 8#64) (8 * (n' + 1)) =
                (region (sp' + 8#64) 8 ⋆ region (sp' + 16#64) (8 * n')) := by
              have he : 8 * (n' + 1) = 8 + 8 * n' := by omega
              rw [he, region_split (by omega)]
              have ha16 : sp' + 8#64 + 8#64 = sp' + 16#64 := by bv_omega
              rw [ha16]
            have hm0 : (region sp' 8 ⋆ (region (sp' + 8#64) 8 ⋆
                (region (sp' + 16#64) (8 * n') ⋆
                  region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)))
                s.dmem := by
              have h1 := hreg_all
              rw [hregs, hns] at h1
              simp only [List.length_singleton, Nat.mul_one] at h1
              rw [show BitVec.ofNat 64 8 = 8#64 from rfl, hsplitS] at h1
              exact sep_cast h1 (by ac_rfl)
            simp only [emitClean, List.map_cons, List.map_nil]
            refine armWp_mono (armStpPreSp_wp (.reg r1) .XZR sz s hsp hm0) ?_
            rintro s' ⟨hsp', hx', hst', hd'⟩
            rw [hreg_val] at hd'
            have hd'' : (cell64 sp' (get s (.reg r1)) ⋆
                (region (sp' + 8#64) 8 ⋆
                  (region (sp' + 16#64) (8 * n') ⋆
                    region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)))
                s'.dmem :=
              sep_mono_r (fun _ hm => sep_mono (fun _ => cell64_region) hm) hd'
            refine hfinish s' hsp' (fun x _ _ => hx' x) hst' ?_
            rw [hregs, hns]
            simp only [List.length_singleton, Nat.mul_one, List.map_cons, List.map_nil,
              array64_cons, array64_nil, sep_emp]
            rw [show BitVec.ofNat 64 8 = 8#64 from rfl, hsplitS]
            exact sep_cast hd'' (by ac_rfl)
        | cons b rest =>
          cases b with
          | SP =>
            exact absurd rfl
              (hregs_ok .SP (by rw [hregs]; exact List.mem_cons_of_mem _ List.mem_cons_self)).1
          | reg r2 =>
            have hrl : rest.length + 2 = regs.length := by
              have := congrArg List.length hregs; simp at this; omega
            have hrest_ns : ∀ r ∈ rest, r ∉ armScratch := fun r hr =>
              hregs_ns r (by rw [hregs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
            have hlen_bd : 8 * regs.length ≤ 2 ^ 64 := by
              simp only [regs, List.length_append, List.length_singleton]; omega
            have hsplitR : region sp' (8 * regs.length) =
                (region sp' 8 ⋆ (region (sp' + 8#64) 8 ⋆
                  region (sp' + 16#64) (8 * rest.length))) := by
              have hlenR : 8 * regs.length = 8 + (8 + 8 * rest.length) := by omega
              rw [hlenR, region_split (by omega), region_split (by omega), BitVec.add_assoc]; rfl
            have hm0 : (region sp' 8 ⋆ (region (sp' + 8#64) 8 ⋆
                (region (sp' + 16#64) (8 * rest.length) ⋆
                  region (sp' + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
                  region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)))
                s.dmem := by
              have h1 := hreg_all
              rw [hsplitR] at h1
              exact sep_cast h1 (by ac_rfl)
            simp only [emitClean, List.map_cons]
            refine armWp_cons (armStpPreSp_wp (.reg r1) (.reg r2) sz s hsp hm0) ?_
            rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
            rw [hreg_val, hreg_val] at hd1
            have hsp₁ : get s₁ .SP = sp' := by simp [get_sp, hsp1, sp']
            refine armWp_mono (armSaveRegs_wp 2 rest s₁
              (R := cell64 sp' (get s (.reg r1)) ⋆ cell64 (sp' + 8#64) (get s (.reg r2)) ⋆
                region (sp' + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
                region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
              (by omega) hrest_ns (hsp₁ ▸ hsp'_al)
              (by rw [hsp₁]; exact sep_cast hd1 (by
                rw [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl]; dsimp only [sp']; ac_rfl))) ?_
            rintro s' ⟨hsp2, hx2, hst2, hd2⟩
            have hmap : rest.map (get s₁) = rest.map (get s) := List.map_congr_left fun r hr => by
              have hrok := hregs_ok r (by
                rw [hregs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
              cases r with
              | SP => exact absurd rfl hrok.1
              | reg x => simp [get_reg, hx1 x]
            rw [hsp₁, hmap] at hd2
            refine hfinish s' (hsp2.trans hsp1)
              (fun x h16 h17 => (hx2 x h16 h17).trans (hx1 x)) (hst2.trans hst1) ?_
            have harr_c : array64 sp' (regs.map (get s)) =
                (cell64 sp' (get s (.reg r1)) ⋆ (cell64 (sp' + 8#64) (get s (.reg r2)) ⋆
                  array64 (sp' + 16#64) (rest.map (get s)))) := by
              rw [hregs]
              simp only [List.map_cons, array64_cons, BitVec.ofNat_eq_ofNat]
              have ha16 : sp' + 8#64 + 8#64 = sp' + 16#64 := by bv_omega
              rw [ha16]
            rw [harr_c]
            exact sep_cast hd2 (by ac_rfl)
  · exact hfb

theorem armLeaveFnFused_spec {h : Host} {k nslots : Nat} {saved : List Reg}
    {s₀ s : MachineData} {ra : Int64} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved)
    (hsp : armFramePreds.spOk (get s .SP))
    (hF : armFrameSize (nslots + saved.length) ≤ 2 ^ 64)
    (hm : s.dmem =⋆
      region (get s .SP + BitVec.ofNat 64 (8 * armFusedSlotBase saved.length)) (8 * nslots) ⋆
      armCsFrameFused
        (get s .SP + BitVec.ofNat 64 (armFrameSize (nslots + saved.length)))
        ra nslots (saved.map (get s₀)) ⋆ G) :
    armMach.FallsTo armCondReads h k (armLeaveFnFused nslots saved).1
      (saved ++ (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch)) []
      (armLeaveFnFused nslots saved).2 s
      (fun s' => get s' .SP =
          get s .SP + BitVec.ofNat 64 (armFrameSize (nslots + saved.length)) ∧
        armFramePreds.raReg s' ra ∧
        (∀ r ∈ saved, get s' r = get s₀ r) ∧
        (s'.dmem =⋆
          armFramePreds.RetAddr
            (get s .SP + BitVec.ofNat 64 (armFrameSize (nslots + saved.length))) ra ⋆
          region (get s .SP) (armFrameSize (nslots + saved.length)) ⋆ G)) post := by
  letI := h
  let tot := nslots + saved.length
  let sz := armFrameSize tot
  let regs : List Reg := saved ++ [.reg .X30]
  let s₀' : MachineData := wr s₀ .X30 ra.toBitVec
  have htot_eq : tot = nslots + saved.length := rfl
  have hF_sz : sz ≤ 2 ^ 64 := hF
  have hge : 8 * tot + 8 ≤ sz := armFrameSize_ge tot
  have hregs_len : regs.length = armFusedSlotBase saved.length := by
    simp [regs, armFusedSlotBase]
  have hcs_ne30 : ∀ r ∈ saved, r ≠ .reg .X30 := fun r hr e => by
    subst e; have := hsub _ hr; simp at this
  have hregs_nd : regs.Nodup := List.nodup_append.mpr
    ⟨hnd, by simp, fun a ha b hb e => by
      simp only [List.mem_singleton] at hb; subst hb; exact hcs_ne30 a ha e⟩
  have hregs_ok : ∀ r ∈ regs, r ≠ .SP ∧ r ∉ armScratch := armCsRegs_ok hsub
  have hmap_s0 : regs.map (get s₀') = saved.map (get s₀) ++ [ra.toBitVec] := by
    dsimp only [regs]
    rw [List.map_append, List.map_singleton,
      List.map_congr_left fun r hr => get_wr_of_ne s₀ .X30 _ r (hcs_ne30 r hr)]
    simp [s₀', get_wr_same]
  have hm_all : (array64 (get s .SP) (regs.map (get s₀')) ⋆
      region (get s .SP + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
      region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G) s.dmem := by
    dsimp only [armCsFrameFused] at hm
    rw [List.length_map, BitVec.add_sub_cancel, ← hregs_len] at hm
    rw [hmap_s0, array64_append]
    simp only [List.length_map, array64_cons, array64_nil, sep_emp]
    dsimp only [tot, sz] at hm ⊢
    exact sep_cast hm (by ac_rfl)
  have hmem_back : (armFramePreds.RetAddr (get s .SP + BitVec.ofNat 64 sz) ra ⋆
      region (get s .SP) sz ⋆ G) s.dmem := by
    have hreg_arr : (region (get s .SP) (8 * regs.length) ⋆
        region (get s .SP + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
        region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G) s.dmem := by
      have hlen : (regs.map (get s₀')).length = regs.length := List.length_map _
      have hm1 : (array64 (get s .SP) (regs.map (get s₀')) ⋆
          (region (get s .SP + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
            region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G))
          s.dmem :=
        sep_cast hm_all (by ac_rfl)
      have hm2 := sep_mono (P' := region (get s .SP) (8 * regs.length))
        (fun _ ha => by
          rw [← hlen]
          exact array64_region (by
            rw [hlen]; simp only [regs, List.length_append, List.length_singleton]; omega) ha) hm1
      exact sep_cast hm2 (by ac_rfl)
    have hsp1 : region (get s .SP) (8 * tot + 8) = (region (get s .SP) (8 * regs.length) ⋆
        region (get s .SP + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots)) := by
      have hrl : 8 * regs.length = 8 * saved.length + 8 := by simp [regs]; omega
      have hs := region_split (a := get s .SP) (n1 := 8 * regs.length) (n2 := 8 * nslots) (by omega)
      rwa [show 8 * regs.length + 8 * nslots = 8 * tot + 8 by omega] at hs
    have hsp2 : region (get s .SP) sz = (region (get s .SP) (8 * tot + 8) ⋆
        region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8)) := by
      have hs := region_split (a := get s .SP) (n1 := 8 * tot + 8)
        (n2 := sz - (8 * tot + 8)) (by omega)
      rw [Nat.add_sub_of_le hge] at hs
      rwa [show get s .SP + BitVec.ofNat 64 (8 * tot + 8) =
        get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64 by rw [BitVec.ofNat_add, BitVec.add_assoc],
        show sz - (8 * tot + 8) = sz - 8 * tot - 8 by omega] at hs
    dsimp only [armFramePreds]; rw [region_zero, emp_sep, hsp2, hsp1]
    exact sep_cast hreg_arr (by ac_rfl)
  have hfinish : ∀ s' : MachineData,
      s'.regs.SP = UInt64.ofBitVec (get s .SP + BitVec.ofNat 64 sz) →
      (∀ r ∈ regs, get s' r = get s₀' r) →
      (∀ x, .reg x ∉ regs → x ≠ .X16 → x ≠ .X17 → get s' (.reg x) = get s (.reg x)) →
      s'.status = s.status → s'.dmem = s.dmem →
      (get s' .SP = get s .SP + BitVec.ofNat 64 sz ∧ armFramePreds.raReg s' ra ∧
        (∀ r ∈ saved, get s' r = get s₀ r) ∧
        (s'.dmem =⋆ armFramePreds.RetAddr (get s .SP + BitVec.ofNat 64 sz) ra ⋆
          region (get s .SP) sz ⋆ G)) ∧
      armMach.Frame armCondReads s s'
        (saved ++ (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch)) [] maskNone :=
    fun s' hsp' hres hx' hst' hd' => by
      refine ⟨⟨by simp [get_sp, hsp'], ?_, fun r hr => ?_, by rw [hd']; exact hmem_back⟩,
        armLeaveFrame_upd hx' hst'⟩
      · have := hres (.reg .X30) (List.mem_append_right _ List.mem_cons_self)
        simpa [armFramePreds, s₀', get_wr_same] using this
      · rw [hres r (List.mem_append_left _ hr), get_wr_of_ne s₀ .X30 _ r (hcs_ne30 r hr)]
  have hfb : _root_.Program.wp (emitClean (armRestoreRegsIns 0 regs ++ armAddSpIns sz))
      (fun s' => (get s' .SP = get s .SP + BitVec.ofNat 64 sz ∧ armFramePreds.raReg s' ra ∧
          (∀ r ∈ saved, get s' r = get s₀ r) ∧
          (s'.dmem =⋆ armFramePreds.RetAddr (get s .SP + BitVec.ofNat 64 sz) ra ⋆
            region (get s .SP) sz ⋆ G)) ∧
        armMach.Frame armCondReads s s'
          (saved ++ (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch)) [] maskNone)
      (fun _ _ => False) s := by
    rw [emitClean_append]
    have hsp0 : get s .SP + BitVec.ofNat 64 (8 * 0) = get s .SP := by simp
    refine armWp_append (armRestoreRegs_wp 0 regs s₀' s hregs_nd hregs_ok hsp
      (R := region (get s .SP + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
        region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
      (by rw [hsp0]; exact sep_cast hm_all (by ac_rfl))) ?_
    rintro s₁ ⟨hsp1, hres1, hx1, hst1, hd1⟩
    refine armWp_mono (by simpa [armAddSp] using armSpOp_wp false sz s₁) ?_
    rintro s' ⟨hsp2, hx2, hst2, hd2⟩
    refine hfinish s' (by rw [hsp2, hsp1]) (fun r hr => ?_) (fun x hnr h16 h17 => ?_)
      (hst2.trans hst1) (hd2.trans hd1)
    · cases r with
      | SP => exact absurd rfl (hregs_ok .SP hr).1
      | reg x =>
        have h16 : x ≠ .X16 := fun e => (hregs_ok (.reg x) hr).2 (by simp [e, armScratch])
        rw [get_reg, hx2 x h16, ← get_reg, hres1 (.reg x) hr]
    · rw [get_reg, hx2 x h16, ← get_reg, hx1 x hnr h16 h17]
  apply armFallsTo_of_wp
  dsimp only [armLeaveFnFused, armLeaveFnFusedIns]
  change _root_.Program.wp (emitClean (if armFitsPairOff sz then
    match regs with
    | [.reg r1] => [armLdpPostSpI r1 .X16 sz]
    | .reg r1 :: .reg r2 :: rest => armRestoreRegsIns 2 rest ++ [armLdpPostSpI r1 r2 sz]
    | _ => armRestoreRegsIns 0 regs ++ armAddSpIns sz
  else armRestoreRegsIns 0 regs ++ armAddSpIns sz)) _ _ _
  split
  · generalize hregs : regs = rs
    cases rs with
    | nil => simp [regs] at hregs
    | cons a as =>
      cases a with
      | SP => exact absurd rfl (hregs_ok .SP (by rw [hregs]; exact List.mem_cons_self)).1
      | reg r1 =>
        cases as with
        | nil =>
          have hlen1 : saved.length = 0 := by
            have h := congrArg List.length hregs
            simp only [regs, List.length_append, List.length_singleton] at h; omega
          have hr1_16 : r1 ≠ .X16 := fun e =>
            (hregs_ok (.reg r1) (by rw [hregs]; exact List.mem_cons_self)).2
              (by simp [e, armScratch])
          rcases Nat.eq_zero_or_pos nslots with hns | hpos
          · have htot0 : tot = 0 := by omega
            have hpad : sz - 8 * tot - 8 = 8 := by
              dsimp only [sz, armFrameSize]; rw [htot0]
            have hm0 : (region (get s .SP + 8#64) 8 ⋆
                (cell64 (get s .SP) (get s₀' (.reg r1)) ⋆ G)) s.dmem := by
              have h1 := hm_all
              rw [hpad, hregs, hns, htot0] at h1
              simp only [Nat.mul_zero, region_zero, BitVec.add_zero,
                List.map_cons, List.map_nil, array64_cons, array64_nil, sep_emp,
                List.length_singleton, Nat.mul_one] at h1
              exact sep_cast h1 (by ac_rfl)
            obtain ⟨vpad, hvpad⟩ := region8_exists_cell64 hm0
            simp only [emitClean, List.map_cons, List.map_nil]
            refine armWp_mono (armLdpPostSp_wp r1 .X16 sz (get s₀' (.reg r1)) vpad (R := G)
              s hr1_16 hsp (sep_cast hvpad (by ac_rfl))) ?_
            rintro s' ⟨hsp', hr1_eq, _, hx', hst', hd'⟩
            refine hfinish s' hsp' (fun r hr => ?_) (fun x hnr h16 _ => ?_) hst' hd'
            · rw [hregs, List.mem_singleton] at hr; subst hr; simp [get_reg, hr1_eq]
            · have hxr1 : x ≠ r1 := fun e => hnr (by rw [hregs, e]; exact List.mem_cons_self)
              simp [get_reg, hx' x hxr1 h16]
          · obtain ⟨n', hns⟩ : ∃ n', nslots = n' + 1 := ⟨nslots - 1, by omega⟩
            have hsplitS : region (get s .SP + 8#64) (8 * (n' + 1)) =
                (region (get s .SP + 8#64) 8 ⋆ region (get s .SP + 16#64) (8 * n')) := by
              have he : 8 * (n' + 1) = 8 + 8 * n' := by omega
              rw [he, region_split (by omega)]
              have ha16 : get s .SP + 8#64 + 8#64 = get s .SP + 16#64 := by bv_omega
              rw [ha16]
            have hm0 : (region (get s .SP + 8#64) 8 ⋆
                (cell64 (get s .SP) (get s₀' (.reg r1)) ⋆
                  region (get s .SP + 16#64) (8 * n') ⋆
                    region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64)
                      (sz - 8 * tot - 8) ⋆ G))
                s.dmem := by
              have h1 := hm_all
              rw [hregs, hns] at h1
              simp only [List.length_singleton, Nat.mul_one, List.map_cons, List.map_nil,
                array64_cons, array64_nil, sep_emp] at h1
              rw [show BitVec.ofNat 64 8 = 8#64 from rfl, hsplitS] at h1
              exact sep_cast h1 (by ac_rfl)
            obtain ⟨v0, hv0⟩ := region8_exists_cell64 hm0
            simp only [emitClean, List.map_cons, List.map_nil]
            refine armWp_mono (armLdpPostSp_wp r1 .X16 sz (get s₀' (.reg r1)) v0
              (R := region (get s .SP + 16#64) (8 * n') ⋆
                region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
              s hr1_16 hsp (sep_cast hv0 (by ac_rfl))) ?_
            rintro s' ⟨hsp', hr1_eq, _, hx', hst', hd'⟩
            refine hfinish s' hsp' (fun r hr => ?_) (fun x hnr h16 _ => ?_) hst' hd'
            · rw [hregs, List.mem_singleton] at hr; subst hr; simp [get_reg, hr1_eq]
            · have hxr1 : x ≠ r1 := fun e => hnr (by rw [hregs, e]; exact List.mem_cons_self)
              simp [get_reg, hx' x hxr1 h16]
        | cons b rest =>
          cases b with
          | SP =>
            exact absurd rfl
              (hregs_ok .SP (by rw [hregs]; exact List.mem_cons_of_mem _ List.mem_cons_self)).1
          | reg r2 =>
            have hnd_r : (XRegOrSp.reg r1 :: XRegOrSp.reg r2 :: rest).Nodup := hregs ▸ hregs_nd
            have hr12 : r1 ≠ r2 := fun e => (List.nodup_cons.mp hnd_r).1 (by simp [e])
            have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_r).2).2
            have hok_rest : ∀ r ∈ rest, r ≠ .SP ∧ r ∉ armScratch := fun r hr =>
              hregs_ok r (by rw [hregs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
            have hr1_not_rest : .reg r1 ∉ rest := fun hm =>
              (List.nodup_cons.mp hnd_r).1 (List.mem_cons_of_mem _ hm)
            have hr2_not_rest : .reg r2 ∉ rest :=
              (List.nodup_cons.mp (List.nodup_cons.mp hnd_r).2).1
            have harr_c : array64 (get s .SP) (regs.map (get s₀')) =
                (cell64 (get s .SP) (get s₀' (.reg r1)) ⋆
                  (cell64 (get s .SP + 8#64) (get s₀' (.reg r2)) ⋆
                    array64 (get s .SP + 16#64) (rest.map (get s₀')))) := by
              rw [hregs]
              simp only [List.map_cons, array64_cons, BitVec.ofNat_eq_ofNat]
              have ha16 : get s .SP + 8#64 + 8#64 = get s .SP + 16#64 := by bv_omega
              rw [ha16]
            have hm0 : (cell64 (get s .SP) (get s₀' (.reg r1)) ⋆
                (cell64 (get s .SP + 8#64) (get s₀' (.reg r2)) ⋆
                  (array64 (get s .SP + 16#64) (rest.map (get s₀')) ⋆
                    region (get s .SP + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
                    region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)))
                s.dmem := by
              have h1 := hm_all
              rw [harr_c] at h1
              exact sep_cast h1 (by ac_rfl)
            rw [emitClean_append]
            refine armWp_append (armRestoreRegs_wp 2 rest s₀' s hnd_rest hok_rest hsp
              (R := cell64 (get s .SP) (get s₀' (.reg r1)) ⋆
                cell64 (get s .SP + 8#64) (get s₀' (.reg r2)) ⋆
                region (get s .SP + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
                region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
              (sep_cast hm0 (by ac_rfl))) ?_
            rintro s₁ ⟨hsp1, hres1, hx1, hst1, hd1⟩
            simp only [emitClean, List.map_cons, List.map_nil]
            refine armWp_mono (armLdpPostSp_wp r1 r2 sz (get s₀' (.reg r1)) (get s₀' (.reg r2)) s₁
              hr12 (hsp1 ▸ hsp) (by rw [hsp1, hd1]; exact hm0)) ?_
            rintro s' ⟨hsp2, hr1_eq, hr2_eq, hx2, hst2, hd2⟩
            refine hfinish s' (by rw [hsp2, hsp1]) (fun r hr => ?_) (fun x hnr h16 h17 => ?_)
              (hst2.trans hst1) (hd2.trans hd1)
            · rw [hregs] at hr
              rcases List.mem_cons.mp hr with rfl | hr
              · simp [get_reg, hr1_eq]
              · rcases List.mem_cons.mp hr with rfl | hr
                · simp [get_reg, hr2_eq]
                · cases r with
                  | SP => exact absurd rfl (hok_rest .SP hr).1
                  | reg x =>
                    have hxr1 : x ≠ r1 := fun e => hr1_not_rest (e ▸ hr)
                    have hxr2 : x ≠ r2 := fun e => hr2_not_rest (e ▸ hr)
                    rw [get_reg, hx2 x hxr1 hxr2, ← get_reg, hres1 (.reg x) hr]
            · rw [hregs, List.mem_cons, List.mem_cons, not_or, not_or] at hnr
              have hxr1 : x ≠ r1 := fun e => hnr.1 (e ▸ rfl)
              have hxr2 : x ≠ r2 := fun e => hnr.2.1 (e ▸ rfl)
              rw [get_reg, hx2 x hxr1 hxr2, ← get_reg, hx1 x hnr.2.2 h16 h17]
  · exact hfb

theorem armFrameSpec_spec : FrameSpec armMach armFrame armCondReads armFramePreds := {
  sp_disj := by simp, scratch_disj := by simp, cs_disj := by simp, ra_disj := by simp,
  argRegs_nodup := by decide, retRegs_nodup := by decide, retAddr_region := fun _ _ _ h => h,
  raReg_of_raRegs := fun _ _ _ h hra => by
    dsimp [armFramePreds] at hra ⊢; rw [← hra]; exact h (.reg .X30) (by simp),
  slots_le_frameSize := armFrameSize_slots,
  spOk_frame := fun _ ns h => aligned16_sub h (armFrameSize_mod ns),
  spEntry_call := fun _ ns h => by
    simpa [BitVec.sub_zero] using aligned16_sub h (armFrameSize_mod ns),
  labelAddr_eq := fun {h} {_} {_} hk hf => letI := h; Host.label_eq_addrOf hk hf,
  label_spec := fun {h} {_} {_} {_} {_} hi hrun => letI := h; Host.eventually_label hi hrun,
  prologue_spec := fun {h} {_} {_} {_} {_} {_} {_} hra hsp _ hm =>
    letI := h; armPrologue_spec hra hsp (by omega) hm,
  epilogue_spec := fun {h} {_} {_} {_} {_} {_} {_} hsp _ hm =>
    letI := h; armEpilogue_spec hsp (by omega) hm,
  slotSt_spec := fun {h} {_} {_} {_} {_} {_} {_} hr hsp hm => letI := h; armSlotSt_spec hr hsp hm,
  slotLd_spec := fun {h} {_} {_} {_} {_} {_} {_} {_} hrd hsp hm =>
    letI := h; armSlotLd_spec hrd hsp hm,
  enterFn_spec := fun {fn h k nslots saved s ra G post} hfn hra hsp _ hsub hF hm => by
    cases hfn; exact armEnterFn_spec hra hsp hsub (by omega) hm,
  leaveFn_spec := fun {fn h k nslots saved s₀ s ra G post} hfn hnd hsub hsp hF hm => by
    cases hfn; exact armLeaveFn_spec hnd hsub hsp (by omega) hm,
  canonAbi_spec := fun {h} {_} {_} {_} {_} {_} {_} ht hr hh =>
    letI := h; armCanonAbi_spec ht hr hh,
  call_spec := fun {h} {_} {_} {_} {_} {_} hc hm hk => letI := h; armCall_spec hc hm hk,
  exitJmp_spec := fun {h} {_} {_} {_} {_} hc hk => letI := h; armExitJmp_spec hc hk,
  ret_spec := fun {h} {_} {_} {_} {_} {_} hc hra _ hk => letI := h; armRet_spec hc hra hk }

@[expose] def armFrameSpec : FrameTarget armMach armFrame armCondReads where
  toFramePreds := armFramePreds; spec := armFrameSpec_spec

/-! ## 6. `NoLab` lemmas -/

section NoLab
open Kraken (Directive)
theorem armPrologue_noLab (ns : Nat) (l : Sym) :
    Directive.label l ∉ (armFrame.prologue ns).1 := emitClean_noLab _ l
theorem armEpilogue_noLab (ns : Nat) (l : Sym) :
    Directive.label l ∉ (armFrame.epilogue ns).1 := emitClean_noLab _ l
theorem armSlotSt_noLab (i : Nat) (r : Reg) (l : Sym) :
    Directive.label l ∉ armFrame.slotSt i r := emitClean_noLab _ l
theorem armSlotLd_noLab (rd : Reg) (i : Nat) (l : Sym) :
    Directive.label l ∉ armFrame.slotLd rd i := emitClean_noLab _ l
theorem armSaveRegs_noLab (base : Nat) (rs : List Reg) (l : Sym) :
    Directive.label l ∉ armSaveRegs base rs := emitClean_noLab _ l
theorem armEnterFn_noLab (nslots : Nat) (saved : List Reg) (l : Sym) :
    Directive.label l ∉ (armEnterFn nslots saved).1 := emitClean_noLab _ l
theorem armLeaveFn_noLab (nslots : Nat) (saved : List Reg) (l : Sym) :
    Directive.label l ∉ (armLeaveFn nslots saved).1 := emitClean_noLab _ l
theorem armSlotStAt_noLab (savedLen i : Nat) (r : Reg) (l : Sym) :
    Directive.label l ∉ armSlotStAt savedLen i r := emitClean_noLab _ l
theorem armSlotLdAt_noLab (savedLen : Nat) (rd : Reg) (i : Nat) (l : Sym) :
    Directive.label l ∉ armSlotLdAt savedLen rd i := emitClean_noLab _ l
theorem armEnterFnFused_noLab (nslots : Nat) (saved : List Reg) (l : Sym) :
    Directive.label l ∉ (armEnterFnFused nslots saved).1 := emitClean_noLab _ l
theorem armLeaveFnFused_noLab (nslots : Nat) (saved : List Reg) (l : Sym) :
    Directive.label l ∉ (armLeaveFnFused nslots saved).1 := emitClean_noLab _ l
theorem armRestoreRegs_noLab (base : Nat) (rs : List Reg) (l : Sym) :
    Directive.label l ∉ armRestoreRegs base rs := emitClean_noLab _ l
theorem armCanonAbi_noLab (t : Ty) (r : Reg) (l : Sym) :
    Directive.label l ∉ (armFrame.canonAbi t r).1 := emitClean_noLab _ l
theorem armCall_noLab (sym l : Sym) : Directive.label l ∉ armFrame.call sym := emitClean_noLab _ l
theorem armExitJmp_noLab (sym l : Sym) : Directive.label l ∉ armFrame.exitJmp sym :=
  emitClean_noLab _ l
theorem armRet_noLab (l : Sym) : Directive.label l ∉ armFrame.ret := emitClean_noLab _ l
theorem armSymAddrReg_noLab (sym : Sym) (rd : Reg) (l : Sym) :
    Directive.label l ∉ armSymAddrReg sym rd := by
  cases rd with
  | reg x => exact armSymAddr_noLab x sym l
  | SP => simp [armSymAddrReg]
theorem armCallReg_noLab (r : Reg) (l : Sym) : Directive.label l ∉ armCallReg r :=
  emitClean_noLab _ l
theorem armJmpReg_noLab (r : Reg) (l : Sym) : Directive.label l ∉ armJmpReg r :=
  emitClean_noLab _ l
end NoLab

/-! ## 6b. `PureB` & `NonPair` lemmas -/

private theorem armSubSpIns_pure (n : Nat) : PureIns 2 (armSubSpIns n) := by
  dsimp only [armSubSpIns]; pure_ins

private theorem armAddSpIns_pure (n : Nat) : PureIns 2 (armAddSpIns n) := by
  dsimp only [armAddSpIns]; pure_ins

private theorem armStSpXRegIns_pure (r : XReg) (o : Nat) : PureIns 2 (armStSpXRegIns r o) := by
  dsimp only [armStSpXRegIns]; pure_ins

private theorem armLdSpXRegIns_pure (r : XReg) (o : Nat) : PureIns 2 (armLdSpXRegIns r o) := by
  dsimp only [armLdSpXRegIns]; pure_ins

macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (
      first
      | exact armSubSpIns_pure _
      | exact armAddSpIns_pure _
      | exact armStSpXRegIns_pure _ _
      | exact armLdSpXRegIns_pure _ _))

theorem armPrologue_pureB (ns : Nat) : PureB (armFrame.prologue ns).1 := by
  refine PureIns.emitClean (n := 4) ?_
  dsimp only [armFrame, armPrologue, armPrologueIns]; pure_ins

theorem armEpilogue_pureB (ns : Nat) : PureB (armFrame.epilogue ns).1 := by
  refine PureIns.emitClean (n := 4) ?_
  dsimp only [armFrame, armEpilogue, armEpilogueIns]; pure_ins

private theorem armSlotStIns_pure (i : Nat) (r : Reg) : PureIns 3 (armSlotStIns i r) := by
  cases r <;> dsimp only [armSlotStIns] <;> pure_ins

private theorem armSlotLdIns_pure (r : Reg) (i : Nat) : PureIns 3 (armSlotLdIns r i) := by
  cases r <;> dsimp only [armSlotLdIns] <;> pure_ins

theorem armSlotSt_pureB (i : Nat) (r : Reg) : PureB (armFrame.slotSt i r) :=
  (armSlotStIns_pure i r).emitClean

theorem armSlotLd_pureB (rd : Reg) (i : Nat) : PureB (armFrame.slotLd rd i) :=
  (armSlotLdIns_pure rd i).emitClean

theorem armCanonAbi_pureB (t : Ty) (r : Reg) : PureB (armFrame.canonAbi t r).1 := by
  have hx : ∀ x, PureIns 1 (armCanonAbiXRegIns t x) := fun x => by
    cases t <;> (try dsimp only [armCanonAbiXRegIns]) <;> pure_ins
  have h3 : PureIns 3 (armCanonAbiIns t r) := by
    cases r with
    | reg x => exact (hx x).mono (by omega)
    | SP =>
      have hx16 := hx .X16
      cases t <;> (try dsimp only [armCanonAbiIns]) <;> pure_ins
  exact h3.emitClean

private theorem armSaveRegsIns_pure :
    ∀ (rs : List Reg) (i : Nat), PureIns (3 * rs.length) (armSaveRegsIns i rs)
  | [], _ => PureIns.nil
  | [r], i => (armSlotStIns_pure i r).mono (by simp)
  | .reg r1 :: .reg r2 :: rs, i => by
    have hp : PureIns 4 (armStpSpXRegIns r1 r2 (8 * i)) := by
      dsimp only [armStpSpXRegIns]
      split
      · exact (PureIns.single rfl).mono (by omega)
      · exact (armStSpXRegIns_pure r1 (8 * i)).append (armStSpXRegIns_pure r2 (8 * i + 8))
    exact (hp.append (armSaveRegsIns_pure rs (i + 2))).mono (by simp; omega)
  | .SP :: .reg r2 :: rs, i =>
    ((armSlotStIns_pure i .SP).append (armSaveRegsIns_pure (.reg r2 :: rs) (i + 1))).mono
      (by simp; omega)
  | .SP :: .SP :: rs, i =>
    ((armSlotStIns_pure i .SP).append (armSaveRegsIns_pure (.SP :: rs) (i + 1))).mono
      (by simp; omega)
  | .reg r1 :: .SP :: rs, i =>
    ((armSlotStIns_pure i (.reg r1)).append (armSaveRegsIns_pure (.SP :: rs) (i + 1))).mono
      (by simp; omega)
termination_by rs _ => rs.length

private theorem armRestoreRegsIns_pure :
    ∀ (rs : List Reg) (i : Nat), PureIns (3 * rs.length) (armRestoreRegsIns i rs)
  | [], _ => PureIns.nil
  | [r], i => (armSlotLdIns_pure r i).mono (by simp)
  | .reg r1 :: .reg r2 :: rs, i => by
    have hp : PureIns 4 (armLdpSpXRegIns r1 r2 (8 * i)) := by
      dsimp only [armLdpSpXRegIns]
      split
      · exact (PureIns.single rfl).mono (by omega)
      · exact (armLdSpXRegIns_pure r1 (8 * i)).append (armLdSpXRegIns_pure r2 (8 * i + 8))
    exact (hp.append (armRestoreRegsIns_pure rs (i + 2))).mono (by simp; omega)
  | .SP :: .reg r2 :: rs, i =>
    ((armSlotLdIns_pure .SP i).append (armRestoreRegsIns_pure (.reg r2 :: rs) (i + 1))).mono
      (by simp; omega)
  | .SP :: .SP :: rs, i =>
    ((armSlotLdIns_pure .SP i).append (armRestoreRegsIns_pure (.SP :: rs) (i + 1))).mono
      (by simp; omega)
  | .reg r1 :: .SP :: rs, i =>
    ((armSlotLdIns_pure (.reg r1) i).append (armRestoreRegsIns_pure (.SP :: rs) (i + 1))).mono
      (by simp; omega)
termination_by rs _ => rs.length

theorem armSaveRegs_pureB {i : Nat} {rs : List Reg} (h : 8 * i + 8 * rs.length ≤ 2 ^ 64) :
    PureB (armSaveRegs i rs) :=
  (armSaveRegsIns_pure rs i).emitClean (by omega)

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] (xs ys : List α)
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hmem := hsub x List.mem_cons_self
    have hlen : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hmem]
      have := List.length_pos_iff.mpr (List.ne_nil_of_mem hmem); omega
    have hrest := ih (ys.erase x) hnd.2 fun z hz =>
      (List.mem_erase_of_ne (fun e => hnd.1 (by subst e; exact hz))).mpr
        (hsub z (List.mem_cons_of_mem _ hz))
    simp; omega

theorem armRestoreRegs_pureB {i : Nat} {rs : List Reg}
    (hnd : rs.Nodup) (hsub : ∀ r ∈ rs, r ∈ armFrame.calleeSaved) :
    PureB (armRestoreRegs i rs) := by
  have hle := nodup_subset_length_le rs armFrame.calleeSaved hnd hsub
  have hlen : armFrame.calleeSaved.length = 11 := rfl
  exact (armRestoreRegsIns_pure rs i).emitClean (by omega)

theorem armEnterFn_pureB {nslots : Nat} {saved : List Reg}
    (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    PureB (armEnterFn nslots saved).1 := by
  have hle := nodup_subset_length_le saved armFrame.calleeSaved hnd hsub
  have hlen : armFrame.calleeSaved.length = 11 := rfl
  refine PureIns.emitClean (n := 3 * (saved.length + 1) + 2) ?_ (by omega)
  dsimp only [armEnterFnIns]
  have hfb : ∀ ns, PureIns (3 * (saved.length + 1) + 2)
      (armSubSpIns (armFrameSize (nslots + saved.length)) ++
        armSaveRegsIns ns (saved ++ [.reg .X30])) := fun ns =>
    ((armSubSpIns_pure _).append (armSaveRegsIns_pure (saved ++ [.reg .X30]) ns)).mono
      (by simp; omega)
  split
  · split
    · exact (PureIns.single rfl).mono (by omega)
    · rename_i r1 r2 rest hregs
      have hrl : rest.length + 2 = saved.length + 1 := by
        have := congrArg List.length hregs; simp at this; omega
      exact (PureIns.cons rfl (armSaveRegsIns_pure rest 2)).mono (by omega)
    · exact hfb nslots
  · split
    · split
      · rename_i r1 rest hregs
        have hrl : rest.length + 1 = saved.length + 1 := by
          have := congrArg List.length hregs; simp at this; omega
        exact (PureIns.cons rfl (armSaveRegsIns_pure rest 2)).mono (by omega)
      · exact hfb nslots
    · exact hfb nslots

theorem armLeaveFn_pureB {nslots : Nat} {saved : List Reg}
    (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    PureB (armLeaveFn nslots saved).1 := by
  have hle := nodup_subset_length_le saved armFrame.calleeSaved hnd hsub
  have hlen : armFrame.calleeSaved.length = 11 := rfl
  refine PureIns.emitClean (n := 3 * (saved.length + 1) + 2) ?_ (by omega)
  dsimp only [armLeaveFnIns]
  have hfb : ∀ ns, PureIns (3 * (saved.length + 1) + 2)
      (armRestoreRegsIns ns (saved ++ [.reg .X30]) ++
        armAddSpIns (armFrameSize (nslots + saved.length))) := fun ns =>
    ((armRestoreRegsIns_pure (saved ++ [.reg .X30]) ns).append (armAddSpIns_pure _)).mono
      (by simp)
  split
  · split
    · exact (PureIns.single rfl).mono (by omega)
    · rename_i r1 r2 rest hregs
      have hrl : rest.length + 2 = saved.length + 1 := by
        have := congrArg List.length hregs; simp at this; omega
      exact ((armRestoreRegsIns_pure rest 2).append (PureIns.single rfl)).mono (by omega)
    · exact hfb nslots
  · split
    · split
      · rename_i r1 rest hregs
        have hrl : rest.length + 1 = saved.length + 1 := by
          have := congrArg List.length hregs; simp at this; omega
        exact ((armRestoreRegsIns_pure rest 2).append (PureIns.single rfl)).mono (by omega)
      · exact hfb nslots
    · exact hfb nslots

theorem armSlotStAt_pureB (savedLen i : Nat) (r : Reg) : PureB (armSlotStAt savedLen i r) :=
  (armSlotStIns_pure (armFusedSlotBase savedLen + i) r).emitClean

theorem armSlotLdAt_pureB (savedLen : Nat) (rd : Reg) (i : Nat) :
    PureB (armSlotLdAt savedLen rd i) :=
  (armSlotLdIns_pure rd (armFusedSlotBase savedLen + i)).emitClean

theorem armEnterFnFused_pureB {nslots : Nat} {saved : List Reg}
    (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    PureB (armEnterFnFused nslots saved).1 := by
  have hle := nodup_subset_length_le saved armFrame.calleeSaved hnd hsub
  have hlen : armFrame.calleeSaved.length = 11 := rfl
  refine PureIns.emitClean (n := 3 * (saved.length + 1) + 2) ?_ (by omega)
  dsimp only [armEnterFnFusedIns]
  have hfb : PureIns (3 * (saved.length + 1) + 2)
      (armSubSpIns (armFrameSize (nslots + saved.length)) ++
        armSaveRegsIns 0 (saved ++ [.reg .X30])) :=
    ((armSubSpIns_pure _).append (armSaveRegsIns_pure (saved ++ [.reg .X30]) 0)).mono
      (by simp; omega)
  split
  · split
    · exact (PureIns.single rfl).mono (by omega)
    · rename_i r1 r2 rest hregs
      have hrl : rest.length + 2 = saved.length + 1 := by
        have := congrArg List.length hregs; simp at this; omega
      exact (PureIns.cons rfl (armSaveRegsIns_pure rest 2)).mono (by omega)
    · exact hfb
  · exact hfb

theorem armLeaveFnFused_pureB {nslots : Nat} {saved : List Reg}
    (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    PureB (armLeaveFnFused nslots saved).1 := by
  have hle := nodup_subset_length_le saved armFrame.calleeSaved hnd hsub
  have hlen : armFrame.calleeSaved.length = 11 := rfl
  refine PureIns.emitClean (n := 3 * (saved.length + 1) + 2) ?_ (by omega)
  dsimp only [armLeaveFnFusedIns]
  have hfb : PureIns (3 * (saved.length + 1) + 2)
      (armRestoreRegsIns 0 (saved ++ [.reg .X30]) ++
        armAddSpIns (armFrameSize (nslots + saved.length))) :=
    ((armRestoreRegsIns_pure (saved ++ [.reg .X30]) 0).append (armAddSpIns_pure _)).mono
      (by simp)
  split
  · split
    · exact (PureIns.single rfl).mono (by omega)
    · rename_i r1 r2 rest hregs
      have hrl : rest.length + 2 = saved.length + 1 := by
        have := congrArg List.length hregs; simp at this; omega
      exact ((armRestoreRegsIns_pure rest 2).append (PureIns.single rfl)).mono (by omega)
    · exact hfb
  · exact hfb

theorem armCall_nonpair (sym : Sym) : NonPair (armFrame.call sym) :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl, fun _ => rfl⟩

theorem armExitJmp_nonpair (sym : Sym) : NonPair (armFrame.exitJmp sym) :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl, fun _ => rfl⟩

theorem armRet_nonpair : NonPair armFrame.ret :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl, fun _ => rfl⟩

/-! ## 7. `ParserChecks` (`Kraken.AArch64.Parser`) -/

section ParserChecks
open Kraken.AArch64.Parser

example : ⸨prog| stp x30, xzr, [sp, #-16]! ⸩ = (armFrame.prologue 0).1 := rfl
example : ⸨prog| ldp x30, x16, [sp], #16 ⸩ = (armFrame.epilogue 0).1 := rfl
example : ⸨prog| sub sp, sp, #1, lsl #12
  str x30, [sp, #4080] ⸩ = (armFrame.prologue 510).1 := rfl
example : ⸨prog| sub sp, sp, #8, lsl #12
  sub sp, sp, #16
  ldr x16, =32768
  str x30, [sp, x16] ⸩ = (armFrame.prologue 4096).1 := rfl
example : ⸨prog| ldr x16, =32768
  ldr x30, [sp, x16]
  add sp, sp, #8, lsl #12
  add sp, sp, #16 ⸩ = (armFrame.epilogue 4096).1 := rfl
example : ⸨prog| ldr x16, =16777216
  sub sp, sp, x16
  ldr x16, =16777200
  str x30, [sp, x16] ⸩ = (armFrame.prologue 2097150).1 := rfl
example : ⸨prog| stp x19, x30, [sp, #-16]! ⸩ = (armEnterFn 0 [.reg .X19]).1 := rfl
example : ⸨prog| ldp x19, x30, [sp], #16 ⸩ = (armLeaveFn 0 [.reg .X19]).1 := rfl
example : ⸨prog| stp x19, x20, [sp, #-32]!
  stp x21, x30, [sp, #16] ⸩ = (armEnterFn 0 [.reg .X19, .reg .X20, .reg .X21]).1 := rfl
example : ⸨prog| ldp x21, x30, [sp, #16]
  ldp x19, x20, [sp], #32 ⸩ = (armLeaveFn 0 [.reg .X19, .reg .X20, .reg .X21]).1 := rfl
example : ⸨prog| stp xzr, x19, [sp, #-32]!
  stp x20, x30, [sp, #16] ⸩ = (armEnterFn 1 [.reg .X19, .reg .X20]).1 := rfl
example : ⸨prog| ldp x20, x30, [sp, #16]
  ldp x16, x19, [sp], #32 ⸩ = (armLeaveFn 1 [.reg .X19, .reg .X20]).1 := rfl
example : ⸨prog| sub sp, sp, #48
  stp x19, x20, [sp, #16]
  stp x21, x30, [sp, #32] ⸩ = (armEnterFn 2 [.reg .X19, .reg .X20, .reg .X21]).1 := rfl
example : ⸨prog| ldp x19, x20, [sp, #16]
  ldp x21, x30, [sp, #32]
  add sp, sp, #48 ⸩ = (armLeaveFn 2 [.reg .X19, .reg .X20, .reg .X21]).1 := rfl
example : ⸨prog| stp x19, x20, [sp, #-48]!
  stp x21, x30, [sp, #16] ⸩ = (armEnterFnFused 2 [.reg .X19, .reg .X20, .reg .X21]).1 := rfl
example : ⸨prog| ldp x21, x30, [sp, #16]
  ldp x19, x20, [sp], #48 ⸩ = (armLeaveFnFused 2 [.reg .X19, .reg .X20, .reg .X21]).1 := rfl
example : ⸨prog| stp x30, xzr, [sp, #-32]! ⸩ = (armEnterFnFused 3 []).1 := rfl
example : ⸨prog| ldp x30, x16, [sp], #32 ⸩ = (armLeaveFnFused 3 []).1 := rfl
example : ⸨prog| str x0, [sp, #32] ⸩ = armSlotStAt 3 0 (.reg .X0) := rfl
example : ⸨prog| ldr x0, [sp, #40] ⸩ = armSlotLdAt 3 (.reg .X0) 1 := rfl
example : ⸨prog| str x0, [sp, #8] ⸩ = armFrame.slotSt 1 (.reg .X0) := rfl
example : ⸨prog| ldr x0, [sp, #8] ⸩ = armFrame.slotLd (.reg .X0) 1 := rfl
example : ⸨prog| ldr x16, =32768
  str x0, [sp, x16] ⸩ = armFrame.slotSt 4096 (.reg .X0) := rfl
example : ⸨prog| ldr x16, =32768
  ldr x0, [sp, x16] ⸩ = armFrame.slotLd (.reg .X0) 4096 := rfl
example : ⸨prog| mov x17, sp
  str x17, [sp, #8] ⸩ = armFrame.slotSt 1 .SP := rfl
example : ⸨prog| ldr x17, [sp, #8]
  mov sp, x17 ⸩ = armFrame.slotLd .SP 1 := rfl
example : ⸨prog| stp x19, x20, [sp, #0]
  stp x21, x22, [sp, #16] ⸩ = armSaveRegs 0 [.reg .X19, .reg .X20, .reg .X21, .reg .X22] := rfl
example : ⸨prog| stp x19, x20, [sp, #8]
  str x21, [sp, #24] ⸩ = armSaveRegs 1 [.reg .X19, .reg .X20, .reg .X21] := rfl
example : ⸨prog| stp x19, x20, [sp, #504] ⸩ = armSaveRegs 63 [.reg .X19, .reg .X20] := rfl
example : ⸨prog| str x19, [sp, #512]
  str x20, [sp, #520] ⸩ = armSaveRegs 64 [.reg .X19, .reg .X20] := rfl
example : ⸨prog| ldp x19, x20, [sp, #0]
  ldp x21, x22, [sp, #16] ⸩ = armRestoreRegs 0 [.reg .X19, .reg .X20, .reg .X21, .reg .X22] := rfl
example : ⸨prog| ldp x19, x20, [sp, #8]
  ldr x21, [sp, #24] ⸩ = armRestoreRegs 1 [.reg .X19, .reg .X20, .reg .X21] := rfl
example : ⸨prog| ldp x19, x20, [sp, #504] ⸩ = armRestoreRegs 63 [.reg .X19, .reg .X20] := rfl
example : ⸨prog| ldr x19, [sp, #512]
  ldr x20, [sp, #520] ⸩ = armRestoreRegs 64 [.reg .X19, .reg .X20] := rfl
example : ⸨prog| uxtb x0, w0 ⸩ = (armFrame.canonAbi .bool (.reg .X0)).1 := rfl
example : ⸨prog| uxtb x0, w0 ⸩ = (armFrame.canonAbi i8 (.reg .X0)).1 := rfl
example : ⸨prog| uxth x0, w0 ⸩ = (armFrame.canonAbi i16 (.reg .X0)).1 := rfl
example : ⸨prog| mov w0, w0 ⸩ = (armFrame.canonAbi i32 (.reg .X0)).1 := rfl
example : ⸨prog| mov x16, sp
  uxtb x16, w16
  mov sp, x16 ⸩ = (armFrame.canonAbi i8 .SP).1 := rfl
example : ⸨prog| bl f ⸩ = armFrame.call "f" := rfl
example : ⸨prog| b f ⸩ = armFrame.exitJmp "f" := rfl
example : ⸨prog| ret ⸩ = armFrame.ret := rfl
example : ⸨prog|
  adrp x0, f
  add x0, x0, :lo12:f
⸩ = armSymAddrReg "f" (.reg .X0) := rfl
example : ⸨prog| blr x8 ⸩ = armCallReg (.reg .X8) := rfl
example : ⸨prog| br x8 ⸩ = armJmpReg (.reg .X8) := rfl

end ParserChecks

end LeanQbe.T.Arm64
