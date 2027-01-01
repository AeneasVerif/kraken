module

public import LeanQbe.T.Arm64.Frame
public import LeanQbe.T.Arm64.IselPure
public import LeanQbe.T.AbiLemmas
import Kraken.AArch64.Parser
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Arm64.IselStepRules

/-!
# AAPCS64 Arm64 Frame Verification
Proves `armFrameSpec : FrameTarget armMach armFrame armCondReads`, `NoLab`, and `ParserChecks`
up to `armFrameSize ns ≤ 2 ^ 64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open Std Std.ExtHashMap Kraken.AArch64
open scoped LeanQbe.T.FC

/-! ## 1. Frame size arithmetic, alignment, and address helpers -/

private theorem armFrameSize_ge (ns : Nat) : 8 * ns + 8 ≤ armFrameSize ns := by
  dsimp [armFrameSize]
  have h1 := Nat.div_add_mod (8 * ns + 8 + 15) 16
  have h2 : (8 * ns + 8 + 15) % 16 ≤ 15 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rw [Nat.mul_comm] at h1
  exact Nat.le_of_add_le_add_right (h1 ▸ Nat.add_le_add_left h2 _)
public theorem armFrameSize_slots (ns : Nat) : 8 * ns ≤ armFrameSize ns :=
  Nat.le_trans (Nat.le_add_right _ 8) (armFrameSize_ge ns)
private theorem armFrameSize_mod (ns : Nat) : armFrameSize ns % 16 = 0 := by
  dsimp [armFrameSize]; exact Nat.mul_mod_left _ 16
private theorem armFrameSize_dvd8 (ns : Nat) : 8 ∣ armFrameSize ns :=
  ⟨2 * ((8 * ns + 8 + 15) / 16), by dsimp [armFrameSize]; rw [Nat.mul_comm, ← Nat.mul_assoc]⟩
public theorem armFrameSize_add0_dvd8 (ns : Nat) : 8 ∣ (armFrameSize ns + 0) :=
  armFrameSize_dvd8 ns
public theorem armSpFrame_aligned (sp : BitVec 64) (ns : Nat) (h : armFramePreds.spEntry sp) :
    (sp - BitVec.ofNat 64 (armFrameSize ns)).toNat % 16 = 0 :=
  aligned16_sub h (armFrameSize_mod ns)

private theorem armCheckSP_eq_false (s : MachineData) (hsp : (get s .SP).toNat % 16 = 0) :
    (s.regs.getRegOrSp RegOrSp.SP % 16#64 != 0#64) = false := by
  have h' : s.regs.SP.toBitVec % 16#64 = 0#64 := by rw [get_sp] at hsp; wnf_omega
  simp [Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, BitVec.take, h']

@[t_step_simp]
public theorem armAtSp_eval [Kraken.Labels] (s : MachineData) (o : Nat) (p : Std.Rco Int64) :
    (atOff .SP o).eval s p = (s.regs.SP.toBitVec + BitVec.ofNat 64 o, s) := by
  dsimp only [AddrExpr.eval, ConstExpr.interp!]
  simp only [Reg64s.getRegOrSp_sp64, BitVec.signed,
    BitVec.ofInt_add, BitVec.ofInt_toInt, ofInt_toInt_ofNat]

@[t_step_simp]
public theorem armAtSpIdx_eval [Kraken.Labels] (s : MachineData) (r : XReg) (p : Std.Rco Int64) :
    (armAtSpIdx r).eval s p = (s.regs.SP.toBitVec + (s.regs.getXReg r).toBitVec, s) := by
  dsimp only [AddrExpr.eval, MemExtRegExpr.interp, BitVec.apply_mem_extend]
  simp only [Reg64s.getRegOrSp_sp64, BitVec.signed, Reg64s.getRegOrZr64, RegOrZr.base]
  exact congrArg (·, s) (ofInt_toInt_add_toNat _ _)

@[t_step_simp]
public theorem armAtSpPre_eval [Kraken.Labels] (s : MachineData) (n : Nat) (p : Std.Rco Int64) :
    (atSpPre n).eval s p = (s.regs.SP.toBitVec - BitVec.ofNat 64 n, { s with regs :=
      { s.regs with SP := UInt64.ofBitVec (s.regs.SP.toBitVec - BitVec.ofNat 64 n) } }) := by
  dsimp only [AddrExpr.eval, ConstExpr.interp!]
  simp only [Reg64s.getRegOrSp_sp64, Reg64s.setRegOrSp_sp64,
    BitVec.signed, show BitVec.ofInt 64 (s.regs.SP.toBitVec.toInt + (-Int64.ofNat n).toInt) =
      s.regs.SP.toBitVec - BitVec.ofNat 64 n by
      rw [BitVec.ofInt_add, BitVec.ofInt_toInt, ← Int64.toInt_toBitVec, BitVec.ofInt_toInt,
        Int64.toBitVec_neg, ← BitVec.sub_eq_add_neg]; rfl]

@[t_step_simp]
public theorem armAtSpPost_eval [Kraken.Labels] (s : MachineData) (n : Nat) (p : Std.Rco Int64) :
    (atSpPost n).eval s p = (s.regs.SP.toBitVec, { s with regs :=
      { s.regs with SP := UInt64.ofBitVec (s.regs.SP.toBitVec + BitVec.ofNat 64 n) } }) := by
  dsimp only [AddrExpr.eval, ConstExpr.interp!]
  simp only [Reg64s.getRegOrSp_sp64, Reg64s.setRegOrSp_sp64,
    BitVec.signed, BitVec.ofInt_add, BitVec.ofInt_toInt, ofInt_toInt_ofNat]

/-! ## 2. Frame helpers & shared building-block `Program.wp` lemmas -/

private theorem armFrame_upd_regs2 {s s' : MachineData} {gClob : List Reg} {fClob : FlagMask}
    (hkeep : ∀ r, r ∉ gClob → get s' r = get s r) (hflg : fClob = maskAll ∨ s'.status = s.status) :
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
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
  have hk63 : k < 2 ^ 63 := Nat.lt_trans hk (by decide)
  rw [show (Int64.ofNat k).toInt = (k : Int) by
      rw [← Int64.toInt_toBitVec]; change (BitVec.ofNat 64 k).toInt = (k : Int)
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
      have h2k : 2 * k < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hk63 (by decide)) (by decide)
      rw [ite_eq_left h2k],
    show ((k : Int) <<< (12 : Nat)) = Int.ofNat (k * 4096) by
      change Int.ofNat (k <<< 12) = Int.ofNat (k * 4096); rw [Nat.shiftLeft_eq]]; rfl

private theorem bv_sub_sub64 (a b c : BitVec 64) : a - b - c = a - (b + c) := by wnf_omega

private theorem armSpOp_wp [Host] (isSub : Bool) (n : Nat) (s : MachineData) :
    _root_.Program.wp (if isSub then armSubSp n else armAddSp n)
      (SpPost (if isSub then get s .SP - BitVec.ofNat 64 n
               else get s .SP + BitVec.ofNat 64 n) s) (fun _ _ => False) s := by
  let opIns (isSub' : Bool) (k : Nat) (sh : ImmShift) := armInsI
    (if isSub' then .SUB_e (.low .SP .W64) (.low .SP .W64)
       (.imm { imm := .int64 (Int64.ofNat k), shift := sh })
     else .ADD_e (.low .SP .W64) (.low .SP .W64)
       (.imm { imm := .int64 (Int64.ofNat k), shift := sh }))
  have immStep (isSub' : Bool) (k : Nat) (sh : ImmShift) (hk : sh = .S12 → k < 4096)
      (s₀ : MachineData) : _root_.Program.wp [.instr (opIns isSub' k sh)]
        (SpPost (let d := match sh with
            | .S0 => BitVec.ofNat 64 k | .S12 => BitVec.ofNat 64 (k * 4096)
          if isSub' then get s₀ .SP - d else get s₀ .SP + d) s₀) (fun _ _ => False) s₀ := by
    cases isSub' <;> cases sh <;> (
      refine armWp_mono (armDirFallsTo_wp (fun {_} _ _ _ _ hkd => by
        simp only [opIns, ↓reduceIte, Bool.false_eq_true, t_step_simp, Reg64s.getRegOrSp_sp64,
          RegWidth.bits]
        first | rw [ofInt_toInt_ofNat] | rw [ofInt_toInt_shl12 k (hk rfl)]
        exact hkd _ rfl)) (by rintro _ rfl; exact ⟨rfl, fun _ _ => rfl, rfl, rfl⟩))
  have twoStep (isSub' : Bool) (hi lo : Nat) (hhi : hi < 4096) (hcomb : hi * 4096 + lo = n) :
      _root_.Program.wp (emitClean [opIns isSub' hi .S12, opIns isSub' lo .S0])
        (SpPost (if isSub' then get s .SP - BitVec.ofNat 64 n
                 else get s .SP + BitVec.ofNat 64 n) s) (fun _ _ => False) s := by
    rw [emitClean_cons]; refine armWp_cons (immStep isSub' hi .S12 (fun _ => hhi) s) ?_
    rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
    refine armWp_mono (immStep isSub' lo .S0 (fun h => by cases h) s₁) ?_
    rintro s' ⟨hsp2, hx2, hst2, hd2⟩
    refine ⟨?_, fun x hx => (hx2 x hx).trans (hx1 x hx), hst2.trans hst1, hd2.trans hd1⟩
    dsimp only at hsp1 hsp2
    cases isSub' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp1 hsp2 ⊢
    · rw [hsp2, show get s₁ .SP = get s .SP + BitVec.ofNat 64 (hi * 4096) by simp [get_sp, hsp1],
        ← hcomb, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [hsp2, show get s₁ .SP = get s .SP - BitVec.ofNat 64 (hi * 4096) by simp [get_sp, hsp1],
        ← hcomb, BitVec.ofNat_add, bv_sub_sub64]
  have pool (op : BitVec 64 → BitVec 64 → BitVec 64) (d : Directive)
      (hd : armDirFallsTo d (wr s .X16 (BitVec.ofNat 64 n)) (fun s' => s' =
        { (wr s .X16 (BitVec.ofNat 64 n)) with regs := { (wr s .X16 (BitVec.ofNat 64 n)).regs with
            SP := UInt64.ofBitVec (op (get s .SP) (BitVec.ofNat 64 n)) } })) :
      _root_.Program.wp [armLdrPool .X16 n, d]
        (SpPost (op (get s .SP) (BitVec.ofNat 64 n)) s) (fun _ _ => False) s := by
    open scoped LeanQbe.T.Arm64.IselStep in dsimp only [armLdrPool]; isel_steps
    refine armWp_mono (armDirFallsTo_wp hd) ?_; rintro _ rfl; exact ⟨by simp, fun x hx => by
      dsimp only; rw [getXReg_with_SP, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm], rfl, rfl⟩
  by_cases h12 : armFitsImm12 n = true
  · cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte, armAddSp, armAddSpIns, armSubSp,
      armSubSpIns, h12, emitClean, List.map_cons, List.map_nil] <;>
      first | exact immStep false n .S0 (fun h => by cases h) s
            | exact immStep true n .S0 (fun h => by cases h) s
  · by_cases h24 : armFitsImm24 n = true
    · have hdiv : n / 4096 < 4096 := by
        have hlt : n < 16777216 := by simpa [armFitsImm24, Nat.blt_eq] using h24
        exact Nat.div_lt_of_lt_mul hlt
      by_cases hmod : (n % 4096 == 0) = true
      · have hmul : n / 4096 * 4096 = n := by
          have hm := beq_iff_eq.mp hmod
          have h1 := Nat.div_add_mod n 4096
          rw [hm, Nat.add_zero, Nat.mul_comm] at h1; exact h1
        cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte, armAddSp, armAddSpIns, armSubSp,
          armSubSpIns, h12, h24, hmod, emitClean, List.map_cons, List.map_nil] <;>
          first | simpa [hmul, opIns] using immStep false (n / 4096) .S12 (fun _ => hdiv) s
                | simpa [hmul, opIns] using immStep true (n / 4096) .S12 (fun _ => hdiv) s
      · have hcomb : n / 4096 * 4096 + n % 4096 = n := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod n 4096
        cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte, armAddSp, armAddSpIns, armSubSp,
          armSubSpIns, h12, h24, hmod] <;>
          first | exact twoStep false (n / 4096) (n % 4096) hdiv hcomb
                | exact twoStep true (n / 4096) (n % 4096) hdiv hcomb
    · cases isSub <;> (
        simp only [↓reduceIte, Bool.false_eq_true, armSubSp, armSubSpIns, armAddSp, armAddSpIns,
          h12, h24, emitClean, List.map_cons, List.map_nil]
        exact pool _ _ (fun {_} _ _ _ _ hk => by
          simp only [t_step_simp, Reg64s.setRegOrSp_sp64, Reg64s.getRegOrSp_sp64, RegWidth.bits,
            ExtRegExpr.interp, BitVec.apply_extend, BitVec.unsigned, Reg64s.getRegOrZr64,
            RegOrZr.base]; rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact hk _ rfl))

private theorem armStore64_All {s : MachineData} {a v : BitVec 64} {R : Mem 64 → Prop}
    {ret : MachineData → Effects} {post : MachineState → Prop} (hmem : (region a 8 ⋆ R) s.dmem)
    (hk : ∀ m', (cell64 a v ⋆ R) m' → (ret { s with dmem := m' }).All post) :
    (s.store (w := .W64) a v ret).All post := by
  obtain ⟨v₀, hv₀⟩ := region_sep_cell64 hmem
  rw [store_All_of_sep s a .W64 v ret post (Int.toBytes 8 v₀.toInt) R hv₀
    (Int.toBytes_length _ _)]
  exact hk _ (Mem.storeInt_sep a 8 (Int.toBytes 8 v₀.toInt) R s.dmem ⟨hv₀, Int.toBytes_length _ _⟩
    v.toInt)

private theorem armStore64_pair_All {s : MachineData} {a v1 v2 : BitVec 64} {R : Mem 64 → Prop}
    {ret : MachineData → Effects} {post : MachineState → Prop}
    (hmem : (region a 8 ⋆ (region (a + 8#64) 8 ⋆ R)) s.dmem)
    (hk : ∀ m', (cell64 a v1 ⋆ (cell64 (a + 8#64) v2 ⋆ R)) m' →
      (ret { s with dmem := m' }).All post) :
    (s.store (w := .W64) a v1 fun s₁ =>
      s₁.store (w := .W64) (a + MemWidth.W64.bytesv) v2 ret).All post :=
  armStore64_All hmem fun m₁ hm1 =>
    armStore64_All (s := { s with dmem := m₁ }) (R := cell64 a v1 ⋆ R)
      (by dsimp only [MemWidth.bytesv]; fperm hm1)
      fun m₂ hm2 => hk m₂ (by dsimp only [MemWidth.bytesv] at hm2; fperm hm2)

private theorem armLoad64_All {s : MachineData} {a v : BitVec 64} {R : Mem 64 → Prop}
    {ret : BitVec 64 → MachineData → Effects} {post : MachineState → Prop}
    (hmem : (cell64 a v ⋆ R) s.dmem) (hk : (ret v s).All post) : (s.load a .W64 ret).All post := by
  rw [load_All_of_sep s a .W64 ret post (Int.toBytes 8 v.toInt) R hmem
    (Int.toBytes_length 8 v.toInt), BitVec.ofInt_ofBytes_toBytes 64 8 rfl v]; exact hk

private theorem armLoad64_pair_All {s : MachineData} {a v1 v2 : BitVec 64} {R : Mem 64 → Prop}
    {ret : BitVec 64 → BitVec 64 → MachineData → Effects} {post : MachineState → Prop}
    (hmem : (cell64 a v1 ⋆ (cell64 (a + 8#64) v2 ⋆ R)) s.dmem) (hk : (ret v1 v2 s).All post) :
    (s.load a .W64 fun x₁ s₁ => s₁.load (a + MemWidth.W64.bytesv) .W64 fun x₂ s₂ =>
      ret x₁ x₂ s₂).All post := armLoad64_All hmem (armLoad64_All (R := cell64 a v1 ⋆ R)
    (by dsimp only [MemWidth.bytesv]; fperm hmem) hk)

private theorem armStAddr_fallsTo (r : XReg) (addr : AddrExpr) (a : BitVec 64) {R : Mem 64 → Prop}
    (s : MachineData) (hbase : addr.base = RegOrSp.SP) (hal : (get s .SP).toNat % 16 = 0)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64), addr.eval s p = (a, s))
    (hmem : (region a 8 ⋆ R) s.dmem) : armDirFallsTo (ins (.STR (zr r .W64) addr)) s
      (fun s' => s'.regs = s.regs ∧ s'.status = s.status ∧
        (cell64 a (get s (.reg r)) ⋆ R) s'.dmem) := by
  intro _ p _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.interpStore,
    AddrExpr.checkSPAlignment, RegWidth.bits]
  simp only [hbase, armCheckSP_eq_false s hal, Bool.false_eq_true, ↓reduceIte,
    haddr p, getRegOrZr_zr, BitVec.setWidth_eq, ← get_reg]
  exact armStore64_All hmem fun _ hm' => hk _ ⟨rfl, rfl, hm'⟩

private theorem armLdAddr_fallsTo (rd : XReg) (addr : AddrExpr) (a v : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData) (hbase : addr.base = RegOrSp.SP)
    (hal : (get s .SP).toNat % 16 = 0)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64), addr.eval s p = (a, s))
    (hmem : (cell64 a v ⋆ R) s.dmem) :
    armDirFallsTo (ins (.LDR (zr rd .W64) (.addr addr))) s (fun s' => s' = wr s rd v) := by
  intro _ p _ _ _ hk
  dsimp only [Directive.interp, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
    AddrExpr.interpLoad, AddrExpr.checkSPAlignment]
  simp only [hbase, armCheckSP_eq_false s hal,
    Bool.false_eq_true, ↓reduceIte, haddr p, MachineData.setRegOrZr, setRegOrZr_zr,
      Kraken.Effects.All]
  refine armLoad64_All hmem ?_; exact hk _ rfl

private theorem armStSpXReg_wp [Host] (r : XReg) (o : Nat) {R : Mem 64 → Prop} (s : MachineData)
    (hr : r ≠ .X16) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (region (get s .SP + BitVec.ofNat 64 o) 8 ⋆ R) s.dmem) :
    _root_.Program.wp (armStSpXReg r o) (fun s' => s'.regs.SP = s.regs.SP ∧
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
    _root_.Program.wp (armLdSpXReg rd o) (fun s' => s'.regs.SP = s.regs.SP ∧
        s'.regs.getXReg rd = UInt64.ofBitVec v ∧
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
    _root_.Program.wp (emitClean (armStpSpXRegIns r1 r2 o)) (fun s' => s'.regs.SP = s.regs.SP ∧
        (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧ s'.status = s.status ∧
        (cell64 (get s .SP + BitVec.ofNat 64 o) (get s (.reg r1)) ⋆
          (cell64 (get s .SP + BitVec.ofNat 64 (o + 8)) (get s (.reg r2)) ⋆ R)) s'.dmem)
      (fun _ _ => False) s := by
  dsimp only [armStpSpXRegIns]; simp only [emitClean_ite]; split
  · rw [show BitVec.ofNat 64 (o + 8) = BitVec.ofNat 64 o + 8#64 from BitVec.ofNat_add _ _,
      ← BitVec.add_assoc] at hmem ⊢
    refine armWp_mono (armDirFallsTo_wp (fun {_} _ _ _ _ hk => by
      dsimp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.checkSPAlignment,
        RegWidth.bits]
      simp only [armCheckSP_eq_false s hal, Bool.false_eq_true, ↓reduceIte, armAtSp_eval, ← get_sp,
        getRegOrZr_zr, BitVec.setWidth_eq, ← get_reg]
      exact armStore64_pair_All hmem fun _ hm' =>
        hk _ ⟨rfl, fun _ _ => rfl, rfl, hm'⟩)) (fun _ h => h)
  · rw [emitClean_append]; refine armWp_append (armStSpXReg_wp r1 o s hr1 hal hmem) ?_
    rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩; have hsp : get s₁ .SP = get s .SP := by simp [get_sp, hsp1]
    refine armWp_mono (armStSpXReg_wp r2 (o + 8)
      (R := cell64 (get s .SP + BitVec.ofNat 64 o) (get s (.reg r1)) ⋆ R) s₁ hr2 (hsp ▸ hal)
      (by rw [hsp]; fperm hd1)) ?_; rintro s' ⟨hsp2, hx2, hst2, hd2⟩
    rw [hsp, show get s₁ (.reg r2) = get s (.reg r2) by
      rw [get_reg, hx1 r2 hr2]; exact (get_reg s r2).symm] at hd2
    exact ⟨hsp2.trans hsp1, fun x hx => (hx2 x hx).trans (hx1 x hx),
      hst2.trans hst1, by fperm hd2⟩

private theorem armLdpSpXReg_wp [Host] (rd1 rd2 : XReg) (o : Nat) (v1 v2 : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData) (hrd : rd1 ≠ rd2) (hrd1 : rd1 ≠ .X16)
    (hal : (get s .SP).toNat % 16 = 0) (hmem : (cell64 (get s .SP + BitVec.ofNat 64 o) v1 ⋆
      (cell64 (get s .SP + BitVec.ofNat 64 (o + 8)) v2 ⋆ R)) s.dmem) :
    _root_.Program.wp (emitClean (armLdpSpXRegIns rd1 rd2 o)) (fun s' => s'.regs.SP = s.regs.SP ∧
        s'.regs.getXReg rd1 = UInt64.ofBitVec v1 ∧ s'.regs.getXReg rd2 = UInt64.ofBitVec v2 ∧
        (∀ x, x ≠ rd1 → x ≠ rd2 → x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
        s'.status = s.status ∧ s'.dmem = s.dmem) (fun _ _ => False) s := by
  dsimp only [armLdpSpXRegIns]; simp only [emitClean_ite]; split
  · refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr (wr s rd1 v1) rd2 v2)
      (fun {_} _ _ _ _ hk => by
        dsimp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.checkSPAlignment]
        simp only [armCheckSP_eq_false s hal, Bool.false_eq_true, ↓reduceIte, armAtSp_eval,
          ← get_sp, MachineData.setRegOrZr, setRegOrZr_zr, Kraken.Effects.All]
        rw [show BitVec.ofNat 64 (o + 8) = BitVec.ofNat 64 o + 8#64 from BitVec.ofNat_add _ _,
          ← BitVec.add_assoc] at hmem
        refine armLoad64_pair_All hmem ?_; exact hk _ rfl)) ?_
    rintro _ rfl; refine ⟨by simp,
      by rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hrd.symm, Reg64s.getXReg_setXReg_same],
      Reg64s.getXReg_setXReg_same _ _ _, fun x hx1 hx2 _ => by
        rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx2.symm,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx1.symm], rfl, rfl⟩
  · rw [emitClean_append]; refine armWp_append (armLdSpXReg_wp rd1 o v1 s hal hmem) ?_
    rintro s₁ ⟨hsp1, hrd1_eq, hx1, hst1, hd1⟩
    have hsp : get s₁ .SP = get s .SP := by simp [get_sp, hsp1]
    refine armWp_mono (armLdSpXReg_wp rd2 (o + 8) v2 (R := cell64 (get s .SP + BitVec.ofNat 64 o)
      v1 ⋆ R) s₁ (hsp ▸ hal) (by rw [hsp, hd1]; fperm hmem)) ?_
    rintro s' ⟨hsp2, hrd2_eq, hx2, hst2, hd2⟩
    exact ⟨hsp2.trans hsp1, by rw [hx2 rd1 hrd hrd1, hrd1_eq], hrd2_eq,
      fun x hx1' hx2' hx16 => by rw [hx2 x hx2' hx16, hx1 x hx1' hx16],
      hst2.trans hst1, hd2.trans hd1⟩

private theorem armStpPreSp_wp [Host] (r1 r2 : XRegOrXzr) (n : Nat) {R : Mem 64 → Prop}
    (s : MachineData) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (region (get s .SP - BitVec.ofNat 64 n) 8 ⋆
      (region (get s .SP - BitVec.ofNat 64 n + 8#64) 8 ⋆ R)) s.dmem) :
    _root_.Program.wp [.instr (armStpPreSpI r1 r2 n)] (fun s' => s'.regs.SP = UInt64.ofBitVec
        (get s .SP - BitVec.ofNat 64 n) ∧ (∀ x, s'.regs.getXReg x = s.regs.getXReg x) ∧
        s'.status = s.status ∧ (cell64 (get s .SP - BitVec.ofNat 64 n) (s.regs.getRegOrZr64 r1) ⋆
          (cell64 (get s .SP - BitVec.ofNat 64 n + 8#64) (s.regs.getRegOrZr64 r2) ⋆ R)) s'.dmem)
      (fun _ _ => False) s := by
  have htake : ∀ x : BitVec 64, x.take 64 = x := fun x =>
    BitVec.eq_of_toNat_eq (by simp [BitVec.take])
  refine armWp_mono (armDirFallsTo_wp (fun {_} _ _ _ _ hk => by
    dsimp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.checkSPAlignment,
      Reg64s.getRegOrZr, RegOrZr.base, RegWidth.bits, Reg64s.getRegOrZr64]
    simp only [armCheckSP_eq_false s hal, Bool.false_eq_true, ↓reduceIte, armAtSpPre_eval, ← get_sp,
      htake]
    exact armStore64_pair_All hmem fun _ hm' => hk _ ⟨rfl, fun _ => rfl, rfl, hm'⟩)) (fun _ h => h)

private theorem armLdpPostSp_wp [Host] (rd1 rd2 : XReg) (n : Nat) (v1 v2 : BitVec 64)
    {R : Mem 64 → Prop} (s : MachineData) (hrd : rd1 ≠ rd2) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (cell64 (get s .SP) v1 ⋆ (cell64 (get s .SP + 8#64) v2 ⋆ R)) s.dmem) :
    _root_.Program.wp [.instr (armLdpPostSpI rd1 rd2 n)]
      (fun s' => s'.regs.SP = UInt64.ofBitVec (get s .SP + BitVec.ofNat 64 n) ∧
        s'.regs.getXReg rd1 = UInt64.ofBitVec v1 ∧ s'.regs.getXReg rd2 = UInt64.ofBitVec v2 ∧
        (∀ x, x ≠ rd1 → x ≠ rd2 → s'.regs.getXReg x = s.regs.getXReg x) ∧
        s'.status = s.status ∧ s'.dmem = s.dmem) (fun _ _ => False) s := by
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr (wr { s with regs := { s.regs with
      SP := UInt64.ofBitVec (get s .SP + BitVec.ofNat 64 n) } } rd1 v1) rd2 v2)
    (fun {_} _ _ _ _ hk => by
      dsimp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.checkSPAlignment]
      simp only [armCheckSP_eq_false s hal, Bool.false_eq_true, ↓reduceIte, armAtSpPost_eval,
        ← get_sp, MachineData.setRegOrZr, setRegOrZr_zr, Kraken.Effects.All]
      refine armLoad64_pair_All hmem ?_; exact hk _ rfl)) ?_
  rintro _ rfl; refine ⟨by simp,
    by rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hrd.symm, Reg64s.getXReg_setXReg_same],
    Reg64s.getXReg_setXReg_same _ _ _, fun x hx1 hx2 => by
      rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx2.symm,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx1.symm]; rfl, rfl, rfl⟩

private theorem armCanonAbiXReg_wp [Host] {t : Ty} {x : XReg} {v : Val t} (s : MachineData)
    (ht : t = .bool ∨ ∃ n ∈ [8, 16, 32], t = .bits n) (hh : GprHolds (get s (.reg x)) t v) :
    _root_.Program.wp (armCanonAbiXReg t x) (fun s' => ∃ s'', s' = s'' ∧
        s''.regs = (wr s x (get s'' (.reg x))).regs ∧ s''.status = s.status ∧
        s''.dmem = s.dmem ∧ AbiGprHolds (get s'' (.reg x)) t v) (fun _ _ => False) s := by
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
      simp only [t_step_simp]
      rcases hk8 with rfl | rfl <;>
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

private theorem armCsRegs_ok {saved : List Reg} (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    ∀ r ∈ saved ++ [.reg .X30], r ≠ .SP ∧ r ∉ armScratch := fun r hr => by
  rcases List.mem_append.mp hr with hs | hx
  · have hcs := hsub r hs; refine ⟨fun e => by subst e; simp at hcs, fun hsc => ?_⟩
    simp only [armScratch, List.mem_cons, List.not_mem_nil, or_false] at hsc
    rcases hsc with rfl | rfl <;> simp at hcs
  · simp only [List.mem_singleton] at hx; subst hx; exact ⟨by decide, by simp [armScratch]⟩

private theorem armSlotSt_wp [Host] (i : Nat) (r : Reg) {R : Mem 64 → Prop} (s : MachineData)
    (hr : r ∉ armScratch) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (region (get s .SP + BitVec.ofNat 64 (8 * i)) 8 ⋆ R) s.dmem) :
    _root_.Program.wp (armSlotSt i r) (fun s' => s'.regs.SP = s.regs.SP ∧
        (∀ x, x ≠ .X16 → x ≠ .X17 → s'.regs.getXReg x = s.regs.getXReg x) ∧
        s'.status = s.status ∧
        (cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s r) ⋆ R) s'.dmem)
      (fun _ _ => False) s := by
  cases r with
  | reg x =>
    exact armWp_mono (armStSpXReg_wp x (8 * i) s
        (fun e => (ne_of_not_mem_armScratch hr).1 (e ▸ rfl)) hal hmem)
      (fun _ ⟨hsp', hx', hst', hd⟩ => ⟨hsp', fun y hy16 _ => hx' y hy16, hst', hd⟩)
  | SP =>
    dsimp only [armSlotSt, armSlotStIns]; simp only [emitClean_append]
    refine armWp_cons (armMovToX_wp .X17 .SP s) ?_; rintro _ rfl
    refine armWp_mono (armStSpXReg_wp .X17 (8 * i) _ (by decide) (by simpa [get_sp] using hal)
      (by simpa [get_sp] using hmem)) ?_; rintro s' ⟨hsp', hx', hst', hd⟩
    rw [get_wr_same] at hd; simp only [get_sp, Reg64s.SP_setXReg] at hsp' hd
    exact ⟨hsp', fun y hy16 hy17 => by
      rw [hx' y hy16, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hy17.symm], hst', hd⟩

private theorem armSlotLd_wp [Host] (rd : Reg) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    (s : MachineData) (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) v ⋆ R) s.dmem) :
    _root_.Program.wp (armSlotLd rd i) (fun s' => get s' rd = v ∧
        (∀ r, r ≠ rd → r ∉ armScratch → get s' r = get s r) ∧ s'.status = s.status ∧
        s'.dmem = s.dmem) (fun _ _ => False) s := by
  cases rd with
  | reg x =>
    refine armWp_mono (armLdSpXReg_wp x (8 * i) v s hal hmem) ?_
    rintro s' ⟨hsp', hrx, hx', hst', hd⟩
    refine ⟨by simp [get_reg, hrx], fun r hr1 hr2 => ?_, hst', hd⟩
    cases r with | SP => simp [get_sp, hsp'] | reg y =>
      exact congrArg UInt64.toBitVec
        (hx' y (fun e => hr1 (e ▸ rfl)) (fun e => hr2 (by simp [e, armScratch])))
  | SP =>
    dsimp only [armSlotLd, armSlotLdIns]; simp only [emitClean_append]
    refine armWp_append (armLdSpXReg_wp .X17 (8 * i) v s hal hmem) ?_
    rintro s₁ ⟨_, hx17, hx1, hst1, hd1⟩
    refine armWp_mono (armMovToSp_wp .X17 s₁) ?_; rintro _ rfl
    refine ⟨by simp [get_sp, get_reg, hx17], fun r hr1 hr2 => ?_, hst1, hd1⟩
    cases r with | SP => exact absurd rfl hr1 | reg y =>
      have hy := ne_of_not_mem_armScratch hr2; simp only [get_reg, getXReg_with_SP]
      exact congrArg UInt64.toBitVec
        (hx1 y (fun e => hy.2 (e ▸ rfl)) (fun e => hy.1 (e ▸ rfl)))

private theorem arm_map_get_eq {rs : List Reg} {s₁ s : MachineData}
    (h16 : ∀ r ∈ rs, r ≠ .SP ∧ r ∉ armScratch)
    (hx : ∀ x, x ≠ .X16 → x ≠ .X17 → s₁.regs.getXReg x = s.regs.getXReg x) :
    rs.map (get s₁) = rs.map (get s) :=
  List.map_congr_left fun r hr => by cases r with
    | SP => exact absurd rfl (h16 .SP hr).1
    | reg x => have hs := ne_of_not_mem_armScratch (h16 (.reg x) hr).2
               simp [get_reg, hx x (fun e => hs.1 (e ▸ rfl)) (fun e => hs.2 (e ▸ rfl))]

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

private theorem ptr_add8_mul (a : BitVec 64) (i : Nat) :
    a + BitVec.ofNat 64 (8 * i) + 8#64 = a + BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

private theorem ptr_add8_mul_add (a : BitVec 64) (i : Nat) :
    a + BitVec.ofNat 64 (8 * i) + 8#64 = a + BitVec.ofNat 64 (8 * i + 8) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem arm_save_single_step [Host] {i : Nat} {r1 : Reg} {rest : List Reg}
    {R : Mem 64 → Prop} {s : MachineData} (h1 : r1 ∉ armScratch)
    (hrest : ∀ r ∈ rest, r ∉ armScratch)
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
  rw [region_split hl, show BitVec.ofNat 64 8 = 8#64 from rfl, ptr_add8_mul] at hm
  refine armWp_append (armSlotSt_wp i r1
    (R := region (get s .SP + BitVec.ofNat 64 (8 * (i + 1))) (8 * rest.length) ⋆ R)
    s h1 hal (fperm% hm)) ?_; rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
  have hsp : get s₁ .SP = get s .SP := by simp [get_sp, hsp1]
  refine armWp_mono (ih s₁ (cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s r1) ⋆ R)
    (hsp ▸ hal) (by rw [hsp]; fperm hd1)) ?_; rintro s' ⟨hsp2, hx2, hst2, hm2⟩
  exact arm_save_step_tl (stepRs := [r1]) hrest hsp1 hst1 hsp2 hx1 hx2 hst2 hm2 fun _ hm' => by
    simp only [List.cons_append, List.nil_append, List.map_cons, array64_cons, List.length_cons,
      List.length_nil] at hm' ⊢
    rw [show get s .SP + BitVec.ofNat 64 (8 * i) + 8 = get s .SP + BitVec.ofNat 64 (8 * (i + 1))
      from ptr_add8_mul (get s .SP) i]
    fperm hm'

private theorem armSaveRegs_wp [Host] (i : Nat) (rs : List Reg) {R : Mem 64 → Prop}
    (s : MachineData) (hlen : 8 * i + 8 * rs.length ≤ 2 ^ 64) (hrs : ∀ r ∈ rs, r ∉ armScratch)
    (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (region (get s .SP + BitVec.ofNat 64 (8 * i)) (8 * rs.length) ⋆ R) s.dmem) :
    _root_.Program.wp (armSaveRegs i rs) (SavePost i rs R s) (fun _ _ => False) s := by
  match rs with
  | [] => simp only [List.length_nil, Nat.mul_zero, region_zero, emp_sep] at hmem
          exact armWp_nil ⟨rfl, fun _ _ _ => rfl, rfl,
            by simpa [List.map_nil, array64_nil, emp_sep] using hmem⟩
  | [r] =>
    refine armWp_mono (armSlotSt_wp i r s (hrs r List.mem_cons_self) hal (by simpa using hmem)) ?_
    rintro s' ⟨hsp', hx', hst', hd⟩; exact ⟨hsp', hx', hst',
      by simpa only [List.map_cons, List.map_nil, array64_cons, array64_nil, sep_emp] using hd⟩
  | r1 :: r2 :: rs' =>
    have htl : ∀ r ∈ r2 :: rs', r ∉ armScratch := fun r hr => hrs r (List.mem_cons_of_mem _ hr)
    have h1 := hrs r1 List.mem_cons_self
    have hmul1 : 8 * (r1 :: r2 :: rs').length = 8 + 8 * (r2 :: rs').length := by
      simp only [List.length_cons, Nat.mul_succ]; rw [Nat.add_comm]
    have hlen_s1 : 8 + 8 * (r2 :: rs').length ≤ 2 ^ 64 :=
      hmul1 ▸ Nat.le_trans (Nat.le_add_left _ (8 * i)) hlen
    have hlen_next1 : 8 * (i + 1) + 8 * (r2 :: rs').length ≤ 2 ^ 64 := by
      rw [Nat.mul_succ, Nat.add_assoc, ← hmul1]; exact hlen
    have step1 (hi : armSaveRegsIns i (r1 :: r2 :: rs') =
        armSlotStIns i r1 ++ armSaveRegsIns (i + 1) (r2 :: rs')) :=
      arm_save_single_step (R := R) h1 htl hi hlen_s1 hal
        (hmul1 ▸ hmem) (fun s₁ _ hal₁ h => armSaveRegs_wp (i + 1) (r2 :: rs') s₁
          hlen_next1 htl hal₁ h)
    cases r1 with | SP => exact step1 (by cases r2 <;> rfl) | reg x1 => cases r2 with
      | SP => exact step1 rfl | reg x2 =>
        have hrs' : ∀ r ∈ rs', r ∉ armScratch := fun r hr => htl r (List.mem_cons_of_mem _ hr)
        dsimp only [armSaveRegs, armSaveRegsIns]; rw [emitClean_append]
        have hmul2 : 8 * (rs'.length + 1 + 1) = 8 + (8 + 8 * rs'.length) := by
          rw [Nat.mul_succ, Nat.mul_succ, Nat.add_comm _ 8, Nat.add_comm (8 * rs'.length) 8]
        simp only [List.length_cons] at hlen hmem
        have hlen_88 : 8 + (8 + 8 * rs'.length) ≤ 2 ^ 64 :=
          hmul2 ▸ Nat.le_trans (Nat.le_add_left _ (8 * i)) hlen
        have hlen_8 : 8 + 8 * rs'.length ≤ 2 ^ 64 :=
          Nat.le_trans (Nat.le_add_left _ 8) hlen_88
        have hlen_next2 : 8 * (i + 2) + 8 * rs'.length ≤ 2 ^ 64 := by
          rw [show 8 * (i + 2) + 8 * rs'.length = 8 * i + (8 + (8 + 8 * rs'.length)) by
            rw [Nat.mul_succ, Nat.mul_succ, Nat.add_assoc, Nat.add_assoc], ← hmul2]
          exact hlen
        rw [hmul2, region_split hlen_88, region_split hlen_8,
          show BitVec.ofNat 64 8 = 8#64 from rfl, ptr_add8_mul_add,
          show get s .SP + BitVec.ofNat 64 (8 * i + 8) + 8#64 =
            get s .SP + BitVec.ofNat 64 (8 * (i + 2)) by
            rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
              ← BitVec.ofNat_add, Nat.mul_succ, Nat.mul_succ, Nat.add_assoc]]
          at hmem
        refine armWp_append (armStpSpXReg_wp x1 x2 (8 * i)
          (R := region (get s .SP + BitVec.ofNat 64 (8 * (i + 2))) (8 * rs'.length) ⋆ R)
          s (fun e => (ne_of_not_mem_armScratch h1).1 (e ▸ rfl))
            (fun e => (ne_of_not_mem_armScratch (htl _ List.mem_cons_self)).1 (e ▸ rfl))
            hal (fperm% hmem)) ?_
        rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
        have hsp : get s₁ .SP = get s .SP := by simp [get_sp, hsp1]
        refine armWp_mono (armSaveRegs_wp (i + 2) rs' s₁
          (R := cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s (.reg x1)) ⋆
            (cell64 (get s .SP + BitVec.ofNat 64 (8 * i + 8)) (get s (.reg x2)) ⋆ R))
          hlen_next2 hrs' (hsp ▸ hal) (by rw [hsp]; fperm hd1)) ?_
        rintro s' ⟨hsp2, hx2, hst2, hm2⟩
        exact arm_save_step_tl (stepRs := [.reg x1, .reg x2]) hrs' hsp1 hst1 hsp2
          (fun x h16 _ => hx1 x h16) hx2 hst2 hm2 fun _ hm => by
            simp only [List.cons_append, List.nil_append, List.map_cons, array64_cons,
              List.length_cons, List.length_nil] at hm ⊢
            rw [show get s .SP + BitVec.ofNat 64 (8 * i) + 8 =
                get s .SP + BitVec.ofNat 64 (8 * i + 8) from ptr_add8_mul_add _ i,
              show get s .SP + BitVec.ofNat 64 (8 * i + 8) + 8 =
                get s .SP + BitVec.ofNat 64 (8 * (i + 2)) by
                rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
                  ← BitVec.ofNat_add, Nat.mul_succ, Nat.mul_succ]]
            fperm hm
termination_by rs.length
decreasing_by
  · exact Nat.lt_succ_self _
  · exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)

private theorem armRestoreRegs_wp [Host] (i : Nat) (rs : List Reg) {R : Mem 64 → Prop}
    (s₀ s : MachineData) (hnd : rs.Nodup) (hsub : ∀ r ∈ rs, r ≠ .SP ∧ r ∉ armScratch)
    (hal : (get s .SP).toNat % 16 = 0)
    (hmem : (array64 (get s .SP + BitVec.ofNat 64 (8 * i)) (rs.map (get s₀)) ⋆ R) s.dmem) :
    _root_.Program.wp (armRestoreRegs i rs) (RestorePost rs s₀ s) (fun _ _ => False) s := by
  match rs with
  | [] => exact armWp_nil ⟨rfl, fun _ h => False.elim (List.not_mem_nil h),
      fun _ _ _ _ => rfl, rfl, rfl⟩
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
    have h1s := ne_of_not_mem_armScratch (hsub (.reg x1) List.mem_cons_self).2
    have h2s :=
      ne_of_not_mem_armScratch (hsub (.reg x2) (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map_cons, array64_cons] at hmem
    rw [show get s .SP + BitVec.ofNat 64 (8 * i) + 8 =
        get s .SP + BitVec.ofNat 64 (8 * i + 8) from ptr_add8_mul_add _ i,
      show get s .SP + BitVec.ofNat 64 (8 * i + 8) + 8 =
        get s .SP + BitVec.ofNat 64 (8 * (i + 2)) by
        rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          ← BitVec.ofNat_add, Nat.mul_succ, Nat.mul_succ]] at hmem
    have hmem' : (cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s₀ (.reg x1)) ⋆
        (cell64 (get s .SP + BitVec.ofNat 64 (8 * i + 8)) (get s₀ (.reg x2)) ⋆
          (array64 (get s .SP + BitVec.ofNat 64 (8 * (i + 2))) (rs'.map (get s₀)) ⋆ R)))
        s.dmem := fperm% hmem
    dsimp only [armRestoreRegs, armRestoreRegsIns]; rw [emitClean_append]
    refine armWp_append (armLdpSpXReg_wp x1 x2 (8 * i) (get s₀ (.reg x1)) (get s₀ (.reg x2)) s
      (fun e => (List.nodup_cons.mp hnd).1 (by simp [e])) (fun e => h1s.1 (e ▸ rfl)) hal hmem') ?_
    rintro s₁ ⟨hsp1, hr1_eq, hr2_eq, hx1, hst1, hd1⟩; have hsp : get s₁ .SP = get s .SP := by
      simp only [get_sp, hsp1]
    refine armWp_mono (armRestoreRegs_wp (i + 2) rs' s₀ s₁
      (R := cell64 (get s .SP + BitVec.ofNat 64 (8 * i)) (get s₀ (.reg x1)) ⋆
        (cell64 (get s .SP + BitVec.ofNat 64 (8 * i + 8)) (get s₀ (.reg x2)) ⋆ R))
      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2 (fun r hr => hsub r
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) (hsp ▸ hal)
      (by rw [hsp, hd1]; fperm hmem')) ?_
    rintro s' ⟨hsp2, hres2, hx2, hst2, hd2⟩
    refine ⟨hsp2.trans hsp, fun q hq => ?_, fun x hx h16 h17 => ?_, hst2.trans hst1, hd2.trans hd1⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · rw [hx2 x1 (fun hm => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hm))
          (fun e => h1s.1 (e ▸ rfl)) (fun e => h1s.2 (e ▸ rfl)), get_reg, hr1_eq]
      · rcases List.mem_cons.mp hq with rfl | hq
        · rw [hx2 x2 (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
            (fun e => h2s.1 (e ▸ rfl)) (fun e => h2s.2 (e ▸ rfl)), get_reg, hr2_eq]
        · exact hres2 q hq
    · simp only [List.mem_cons, XRegOrSp.reg.injEq, not_or] at hx
      rw [hx2 x hx.2.2 h16 h17, get_reg, hx1 x hx.1 hx.2.1 h16]; rfl
termination_by rs.length
decreasing_by exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)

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
      region (sp' + BitVec.ofNat 64 (8 * ns) + 8#64) (armFrameSize ns - 8 * ns - 8) ⋆ G) := by
    dsimp only [sp']; fperm hmem
  apply armFallsTo_of_wp; dsimp only [armPrologue, armPrologueIns]; cases ns with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, emitClean, List.map_cons, List.map_nil]
    have hm0 : (region (get s .SP - BitVec.ofNat 64 16) 8 ⋆
        (region (get s .SP - BitVec.ofNat 64 16 + 8#64) 8 ⋆ G)) s.dmem := by
      simpa [sp', armFrameSize, Nat.mul_zero, region_zero, emp_sep, BitVec.add_zero] using hm'
    refine armWp_mono (armStpPreSp_wp (.reg .X30) .XZR 16 s hsp hm0) ?_
    rintro s' ⟨hsp', hx', hst', hd'⟩
    rw [show s.regs.getRegOrZr64 (.reg .X30) = ra.toBitVec by
      simpa [Reg64s.getRegOrZr64, get_reg] using hra] at hd'
    have hd'' : (cell64 (get s .SP - 16#64) ra.toBitVec ⋆
        (region (get s .SP - 16#64 + 8#64) 8 ⋆ G)) s'.dmem :=
      sep_mono_r (fun _ => sep_mono (fun _ => cell64_region)) hd'
    refine ⟨⟨by simp [get_sp, hsp', armFrameSize], ?_⟩, armFrame_upd_regs2
      (armKeep_regs _ (fun e => absurd List.mem_cons_self e) fun x _ => hx' x) (Or.inr hst')⟩
    simp only [armFrameSize, Nat.mul_zero, region_zero, BitVec.add_zero]
    fperm hd''
  | succ ns' =>
    simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, emitClean_append]
    refine armWp_append (armSpOp_wp true (armFrameSize (ns' + 1)) s) ?_
    rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩; have hsp₁ : get s₁ .SP = sp' := by simp [get_sp, hsp1, sp']
    refine armWp_mono (armStSpXReg_wp .X30 (8 * (ns' + 1)) s₁ (by decide)
      (hsp₁ ▸ aligned16_sub hsp (armFrameSize_mod (ns' + 1))) (by rw [hsp₁, hd1]; exact hm')) ?_
    rintro s' ⟨hsp2, hx2, hst2, hm2⟩
    rw [hsp₁, show get s₁ (.reg .X30) = ra.toBitVec by
      rw [get_reg, hx1 .X30 (by decide)]; exact hra] at hm2; dsimp only [sp'] at hm2
    exact ⟨⟨by simp [get_sp, hsp2, hsp1], by fperm hm2⟩,
      armFrame_upd_regs2 (armKeep_regs _ (fun e => absurd List.mem_cons_self e) fun x hx => by
        have h16 : x ≠ .X16 := fun e => hx (by simp [e, armScratch])
        rw [hx2 x h16, hx1 x h16]) (Or.inr (hst2.trans hst1))⟩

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
  have hmem_back : s.dmem =⋆ region (get s .SP + BitVec.ofNat 64 (armFrameSize ns)) 0 ⋆
      region (get s .SP + BitVec.ofNat 64 (8 * ns)) (armFrameSize ns - 8 * ns) ⋆ G := by
    have h8le : 8 ≤ armFrameSize ns - 8 * ns := Nat.le_sub_of_add_le' hge
    have hsum : 8 + (armFrameSize ns - 8 * ns - 8) = armFrameSize ns - 8 * ns :=
      Nat.add_sub_of_le h8le
    have hfit : 8 + (armFrameSize ns - 8 * ns - 8) ≤ 2 ^ 64 := by
      rw [hsum]; exact Nat.le_trans (Nat.sub_le (armFrameSize ns) (8 * ns)) hF
    have hr := sep_mono (fun _ hc => cell64_region hc) (fperm% hmem :
      (cell64 (get s .SP + BitVec.ofNat 64 (8 * ns)) ra.toBitVec ⋆
        (region (get s .SP + BitVec.ofNat 64 (8 * ns) + 8#64) (armFrameSize ns - 8 * ns - 8) ⋆ G))
        s.dmem)
    rw [← sep_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← region_split hfit, hsum] at hr
    rw [region_zero]; fperm hr
  apply armFallsTo_of_wp; dsimp only [armEpilogue, armEpilogueIns]; cases ns with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, emitClean, List.map_cons, List.map_nil]
    obtain ⟨vpad, hvpad⟩ := region_sep_cell64
      (show (region (get s .SP + 8#64) 8 ⋆ (cell64 (get s .SP) ra.toBitVec ⋆ G)) s.dmem by
        have hm0 : ((cell64 (get s .SP) ra.toBitVec ⋆ region (get s .SP + 8#64) 8) ⋆ G) s.dmem := by
          simpa [armFrameSize] using hmem
        fperm hm0)
    refine armWp_mono (armLdpPostSp_wp .X30 .X16 16 ra.toBitVec vpad (R := G) s (by decide) hsp
      (by fperm hvpad)) ?_; rintro s' ⟨hsp', hx30, _, hx', hst', hd'⟩
    refine ⟨⟨by simp [get_sp, hsp', armFrameSize], by simp [get_reg, hx30], by
      rw [hd']; exact hmem_back⟩, armFrame_upd_regs2 (armKeep_regs _
        (fun e => absurd List.mem_cons_self e) fun x hx =>
        hx' x (fun e => hx (by simp [e])) (fun e => hx (by simp [e, armScratch]))) (Or.inr hst')⟩
  | succ ns' =>
    simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, emitClean_append]
    refine armWp_append (armLdSpXReg_wp .X30 (8 * (ns' + 1)) ra.toBitVec
      (R := region (get s .SP + BitVec.ofNat 64 (8 * (ns' + 1)) + 8#64)
        (armFrameSize (ns' + 1) - 8 * (ns' + 1) - 8) ⋆ G) s hsp (by fperm hmem)) ?_
    rintro s₁ ⟨hsp1, hx30, hx1, hst1, hd1⟩
    refine armWp_mono (armSpOp_wp false (armFrameSize (ns' + 1)) s₁) ?_
    rintro s' ⟨hsp2, hx2, hst2, hd2⟩
    refine ⟨⟨by simp [get_sp, hsp2, hsp1], by rw [get_reg, hx2 .X30 (by decide), hx30], by
      rw [hd2, hd1]; exact hmem_back⟩, armFrame_upd_regs2 (armKeep_regs _
        (fun e => absurd List.mem_cons_self e) fun x hx => by
          have h16 : x ≠ .X16 := fun e => hx (by simp [e, armScratch])
          rw [hx2 x h16, hx1 x (fun e => hx (by simp [e])) h16]) (Or.inr (hst2.trans hst1))⟩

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

private theorem armSpOff_spec {h : Host} {k : Nat} {rd : Reg} {off : Nat} {s : MachineData}
    {post : MachineState → Prop} (hsp : rd ≠ .SP) :
    armMach.FallsTo armCondReads h k (armSpOff rd off) (rd :: armScratch) [] maskNone s
      (fun s' => get s' rd = get s .SP + BitVec.ofNat 64 off ∧ s'.dmem = s.dmem) post := by
  cases rd with
  | SP => exact absurd rfl hsp
  | reg xd =>
    letI := h; apply armFallsTo_of_wp; dsimp only [armSpOff, armSpOffIns]; simp only [emitClean_ite]
    split
    · refine armWp_mono (armDirFallsTo_wp (Q := fun s' =>
        s' = wr s xd (get s .SP + BitVec.ofNat 64 off)) (fun {_} _ _ _ _ hk => by
        simp only [t_step_simp, Reg64s.getRegOrSp_sp64, RegWidth.bits, ofInt_toInt_ofNat]
        exact hk _ rfl)) ?_
      rintro _ rfl; exact ⟨⟨get_wr_same _ _ _, rfl⟩, armFrame_upd_regs2
        (fun r hr => get_wr_of_ne s xd _ r (fun e => hr (e ▸ List.mem_cons_self))) (Or.inr rfl)⟩
    · refine armWp_cons (armLdrPoolBv_wp .X16 (BitVec.ofNat 64 off) s) ?_; rintro _ rfl
      refine armWp_mono (armDirFallsTo_wp (Q := fun s' =>
        s' = wr (wr s .X16 (BitVec.ofNat 64 off)) xd (get s .SP + BitVec.ofNat 64 off))
        (fun {_} _ _ _ _ hk => by
          simp only [t_step_simp, Reg64s.getRegOrSp_sp64, RegWidth.bits, ExtRegExpr.interp,
            BitVec.apply_extend, BitVec.unsigned, Reg64s.getRegOrZr64, RegOrZr.base]
          rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]; exact hk _ rfl)) ?_
      rintro _ rfl; exact ⟨⟨get_wr_same _ _ _, rfl⟩, armFrame_upd_regs2 (fun r hr => by
        rw [List.mem_cons, not_or] at hr; rw [get_wr_of_ne _ xd _ r hr.1,
          get_wr_of_ne _ .X16 _ r (fun e => hr.2 (by simp [e, armScratch]))]) (Or.inr rfl)⟩

private theorem armCanonAbi_spec {h : Host} {k : Nat} {t : Ty} {r : Reg} {v : Val t}
    {s : MachineData} {post : MachineState → Prop}
    (ht : t = .bool ∨ ∃ n ∈ [8, 16, 32, 64], t = .bits n)
    (_hr : r ∉ armScratch) (hh : GprHolds (get s r) t v) :
    armMach.FallsTo armCondReads h k (armCanonAbi t r).1 (r :: armScratch) []
      (armCanonAbi t r).2 s (fun s' => AbiGprHolds (get s' r) t v ∧ s'.dmem = s.dmem) post := by
  letI := h; by_cases h64 : t = .bits 64
  · subst h64; cases r <;> exact Machine.FallsTo.nil ⟨abiGprHolds_bits64_of_gprHolds hh, rfl⟩
  · have htS : t = .bool ∨ ∃ n ∈ [8, 16, 32], t = .bits n := by
      rcases ht with rfl | ⟨n, hn, rfl⟩; · exact Or.inl rfl
      · refine Or.inr ⟨n, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> first | (simp; done) | exact absurd rfl h64
    cases r with
    | reg x =>
      apply armFallsTo_of_wp; refine armWp_mono (armCanonAbiXReg_wp s htS hh) ?_
      rintro _ ⟨s'', rfl, hregs, hst, hd, hAbi⟩
      exact ⟨⟨hAbi, hd⟩, armFrame_upd_regs2 (armKeep_regs _
        (fun _ => by rw [hregs]; exact Reg64s.SP_setXReg _ _ _) (fun y hy => by
          rw [hregs]
          exact Reg64s.getXReg_setXReg_of_ne _ _ _ _ fun e => hy (by simp [e]))) (Or.inr hst)⟩
    | SP =>
      have hcan : armCanonAbi t .SP = (emitClean ([armMovToXI .X16 .SP] ++
          armCanonAbiXRegIns t .X16 ++ [armMovToSpI .X16]), maskNone) := by
        rcases htS with rfl | ⟨n, hn, rfl⟩; · rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
          simp [armCanonAbi, armCanonAbiIns, (by rcases hn with rfl | rfl | rfl <;> decide :
            (n == 8 || n == 16 || n == 32) = true)]
      apply armFallsTo_of_wp; rw [hcan]; dsimp only; simp only [emitClean_append]
      refine armWp_cons (armMovToX_wp .X16 .SP s) ?_; rintro _ rfl
      refine armWp_append (armCanonAbiXReg_wp _ htS (by simpa [get_wr_same] using hh)) ?_
      rintro s₂ ⟨s'', rfl, hregs, hst, hd, hAbi⟩
      refine armWp_mono (armMovToSp_wp .X16 s₂) ?_; rintro _ rfl
      exact ⟨⟨by simpa [get_sp] using hAbi, hd⟩, armFrame_upd_regs2 (armKeep_regs _
        (fun e => absurd List.mem_cons_self e) (fun y hy => by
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

private theorem armSymAddrReg_spec {h : Host} {k : Nat} {sym : Sym} {rd : Reg} {s : MachineData}
    {post : MachineState → Prop} (hrd : rd ≠ armFrame.sp ∧ rd ∉ armFrame.scratch) :
    armMach.FallsTo armCondReads h k (armSymAddrReg sym rd) (rd :: armScratch) [] maskNone s
      (fun s' => armMach.getGpr s' rd = (armMach.labelAddr h sym).toBitVec ∧ s'.dmem = s.dmem)
      post := by cases rd with | SP => exact absurd rfl hrd.1 | reg x =>
    exact Machine.FallsTo.weaken (armSymAddr_spec (h := h) (k := k) (d := x) (sym := sym))
      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      subst hr; exact List.mem_cons_self)
      (fun _ hv => False.elim (List.not_mem_nil hv)) rfl

private theorem arm_signed_ofBitVec (v : BitVec 64) : Int64.ofInt v.signed = Int64.ofBitVec v := by
  rw [← Int64.toBitVec_ofBitVec v]; simp [BitVec.signed]

public theorem armAdr_spec {h : Host} {k : Nat} {d : XReg} {sym : Sym} {s : MachineData}
    {post : MachineState → Prop} :
    armMach.FallsTo armCondReads h k [armAdr d sym] [.reg d] [] maskNone s
      (fun s' => get s' (.reg d) = (armMach.labelAddr h sym).toBitVec ∧ s'.dmem = s.dmem)
      post := by
  letI := h; intro hc hk
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  dsimp only [armAdr]; simp only [t_step_simp, RegWidth.bits, BitVec.setWidth_eq]
  rw [show BitVec.ofInt 64 (Kraken.label! sym).toInt = (Kraken.label! sym).toBitVec by
    rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]]
  exact hk (wr s d (Kraken.label! sym).toBitVec) ⟨get_wr_same _ _ _, rfl⟩
    (armFrame_upd_regs2 (fun r hr => get_wr_of_ne s d _ r (fun e => hr (e ▸ List.mem_cons_self)))
      (Or.inr rfl))

public theorem armCallReg_spec {h : Host} {k : Nat} {r : Reg} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hr : r ≠ .SP) (hc : (armCallReg r).IsInfixAt Host.prog k)
    (hmem : s.dmem =⋆ region (get s .SP - 0#64) 0 ⋆ G)
    (hk : ∀ s' : MachineData, get s' .SP = get s .SP - 0#64 →
      armMach.Frame armCondReads s s' (.SP :: [.reg .X30] ++ armScratch) [] maskAll →
      get s' (.reg .X30) = (Host.addrOf (k + (armCallReg r).length)).toBitVec →
      (s'.dmem =⋆ region (get s' .SP) 0 ⋆ G) →
      Eventually (step1 Host.exe) post ⟨s', Int64.ofBitVec (get s r)⟩) :
    armMach.Run h k s post := by
  cases r with | SP => exact absurd rfl hr | reg x =>
    letI := h; refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
    simp only [t_step_simp, Reg64s.setRegOrZr_reg64, getRegOrZr_zr, RegWidth.bits, MemWidth.bits,
      BitVec.setWidth_eq]
    rw [show BitVec.ofInt 64 (Host.addrOf (k + 1)).toInt = (Host.addrOf (k + 1)).toBitVec by
        rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt],
      arm_signed_ofBitVec (s.regs.getXReg x).toBitVec]
    refine hk (wr s .X30 (Host.addrOf (k + 1)).toBitVec) (by simp [get_sp]) ?_
      (get_wr_same _ _ _) (by simpa [get_sp] using hmem)
    exact armFrame_upd_regs (armKeep_regs _ (fun _ => rfl) (fun y hy =>
      Reg64s.getXReg_setXReg_of_ne _ _ _ _ fun e => hy (by simp [e]))) (Or.inl rfl)

private theorem armJmpReg_spec {h : Host} {k : Nat} {r : Reg} {s : MachineData}
    {post : MachineState → Prop}
    (hr : r ≠ .SP) (hc : (armJmpReg r).IsInfixAt Host.prog k)
    (hk : ∀ s' : MachineData, armMach.Frame armCondReads s s' armScratch [] maskNone →
      s'.dmem = s.dmem → Eventually (step1 Host.exe) post ⟨s', Int64.ofBitVec (get s r)⟩) :
    armMach.Run h k s post := by
  cases r with | SP => exact absurd rfl hr | reg x =>
    letI := h; refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
    simp only [t_step_simp, getRegOrZr_zr, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq,
      arm_signed_ofBitVec]
    exact hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl

private theorem armCallTable_spec {h : Host} {k : Nat} {tblName : Sym} {r : Reg}
    {idx : BitVec 32} {s : MachineData} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hr : armFrame.callIdxReg? = some r)
    (hc : (armFrame.callTable tblName r).IsInfixAt Host.prog k)
    (hidx : AbiGprHolds (get s r) i32 idx)
    (hmem : s.dmem =⋆ region (get s .SP - 0#64) 0 ⋆ G)
    (hk : ∀ s' : MachineData, get s' .SP = get s .SP - 0#64 →
      armMach.Frame armCondReads s s' (.SP :: [.reg .X30] ++ armScratch) [] maskAll →
      get s' (.reg .X30) = (Host.addrOf (k + (armFrame.callTable tblName r).length)).toBitVec →
      (s'.dmem =⋆ region (get s' .SP) 0 ⋆ G) →
      Eventually (step1 Host.exe) post
        ⟨s', Int64.ofBitVec ((hostLabel h tblName).toBitVec + BitVec.ofNat 64 (4 * idx.toNat))⟩) :
    armMach.Run h k s post := by
  cases hr; letI := h
  have hlen : (armCallTable tblName (.reg .X9)).length = 3 := rfl
  have hget : ∀ (i : Nat) (hi : i < 3),
      Host.prog[k + i]? = some ((armCallTable tblName (.reg .X9))[i]'(hlen ▸ hi)) :=
    fun i hi => List.isInfixAt_iff_getElem?.mp hc i (hlen ▸ hi)
  have h0 : [armAdr .X16 tblName].IsInfixAt Host.prog k :=
    List.isInfixAt_singleton.mpr (hget 0 (by decide))
  have h1 : Host.prog[k + 1]? = some (.instr (armInsI (.ADD_s (zr .X16 .W64) (zr .X16 .W64)
      { reg := zr .X9 .W64, amount := 2, shift := .LSL }))) := hget 1 (by decide)
  have h2 : (armCallReg (.reg .X16)).IsInfixAt Host.prog (k + 2) :=
    List.isInfixAt_singleton.mpr (hget 2 (by decide))
  refine armAdr_spec h0 fun s₁ ⟨hx16, hdm1⟩ hfr1 => ?_
  have hsp1 : get s₁ .SP = get s .SP := hfr1.1 .SP (by simp)
  have hx9 : (s₁.regs.getXReg .X9).toBitVec = idx.setWidth 64 :=
    (hfr1.1 (.reg .X9) (by simp)).trans hidx.2
  refine Host.eventually_of_interp_cps h1 ?_
  simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
  rw [show (Int64.toInt 2).toNat = 2 from rfl, hx9,
      show (s₁.regs.getXReg .X16).toBitVec = (hostLabel h tblName).toBitVec from hx16,
      show idx.setWidth 64 <<< 2 = BitVec.ofNat 64 (4 * idx.toNat) by
        apply BitVec.eq_of_toNat_eq
        have hlt : idx.toNat < 2 ^ 64 := Nat.lt_trans idx.isLt (by decide)
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq, Nat.mul_comm]]
  let s₂ := wr s₁ .X16 ((hostLabel h tblName).toBitVec + BitVec.ofNat 64 (4 * idx.toNat))
  have hsp2 : get s₂ .SP = get s .SP := (get_wr_of_ne _ _ _ _ (by decide)).trans hsp1
  refine armCallReg_spec (s := s₂) (by decide) h2 (by rwa [dmem_wr, hdm1, hsp2])
    fun s' hsp' hfr3 hra' hm' => hk s' (by rwa [hsp2] at hsp') ?_
      (by
        rw [show (armCallReg (.reg .X16)).length = 1 from rfl, Nat.add_assoc] at hra'
        rwa [show (armFrame.callTable tblName (.reg .X9)).length = 3 from rfl])
      (by simpa [get_wr_same] using hm')
  refine armFrame_upd_regs (fun r₀ hr₀ => (hfr3.1 r₀ hr₀).trans ?_) (Or.inl rfl)
  exact (get_wr_of_ne _ _ _ _ (fun e => hr₀ (by simp [e, armScratch]))).trans
    (hfr1.1 r₀ (fun e => hr₀ (by simp at e; simp [e, armScratch])))

public theorem armCallTableLarge_spec {h : Host} {k : Nat} {tblName : Sym} {r : Reg}
    {idx : BitVec 32} {s : MachineData} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hr : armFrameLarge.callIdxReg? = some r)
    (hc : (armFrameLarge.callTable tblName r).IsInfixAt Host.prog k)
    (hidx : AbiGprHolds (get s r) i32 idx)
    (hmem : s.dmem =⋆ region (get s .SP - 0#64) 0 ⋆ G)
    (hk : ∀ s' : MachineData, get s' .SP = get s .SP - 0#64 →
      armMach.Frame armCondReads s s' (.SP :: [.reg .X30] ++ armScratch) [] maskAll →
      get s' (.reg .X30) = (Host.addrOf (k + (armFrameLarge.callTable tblName r).length)).toBitVec →
      (s'.dmem =⋆ region (get s' .SP) 0 ⋆ G) →
      Eventually (step1 Host.exe) post
        ⟨s', Int64.ofBitVec ((hostLabel h tblName).toBitVec + BitVec.ofNat 64 (4 * idx.toNat))⟩) :
    armMach.Run h k s post := by
  cases hr; letI := h
  have hsplit : armFrameLarge.callTable tblName (.reg .X9) =
      armSymAddr .X16 tblName ++
        [ins (.ADD_s (zr .X16 .W64) (zr .X16 .W64)
           { reg := zr .X9 .W64, amount := 2, shift := .LSL }),
         ins (.BLR (zr .X16 .W64))] := rfl
  obtain ⟨h01, h23⟩ := (hsplit ▸ hc).append
  have h2 : Host.prog[k + 2]? = some (.instr (armInsI (.ADD_s (zr .X16 .W64) (zr .X16 .W64)
      { reg := zr .X9 .W64, amount := 2, shift := .LSL }))) := by
    simpa [armSymAddr] using List.isInfixAt_iff_getElem?.mp h23 0 (by decide)
  have h3 : (armCallReg (.reg .X16)).IsInfixAt Host.prog (k + 3) :=
    List.isInfixAt_singleton.mpr (by
      simpa [armSymAddr, Nat.add_assoc] using List.isInfixAt_iff_getElem?.mp h23 1 (by decide))
  refine armSymAddr_spec h01 fun s₁ ⟨hx16, hdm1⟩ hfr1 => ?_
  have hsp1 : get s₁ .SP = get s .SP := hfr1.1 .SP (by simp)
  have hx9 : (s₁.regs.getXReg .X9).toBitVec = idx.setWidth 64 :=
    (hfr1.1 (.reg .X9) (by simp)).trans hidx.2
  refine Host.eventually_of_interp_cps h2 ?_
  simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
  rw [show (Int64.toInt 2).toNat = 2 from rfl, hx9,
      show (s₁.regs.getXReg .X16).toBitVec = (hostLabel h tblName).toBitVec from hx16,
      show idx.setWidth 64 <<< 2 = BitVec.ofNat 64 (4 * idx.toNat) by
        apply BitVec.eq_of_toNat_eq
        have hlt : idx.toNat < 2 ^ 64 := Nat.lt_trans idx.isLt (by decide)
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq, Nat.mul_comm]]
  let s₂ := wr s₁ .X16 ((hostLabel h tblName).toBitVec + BitVec.ofNat 64 (4 * idx.toNat))
  have hsp2 : get s₂ .SP = get s .SP := (get_wr_of_ne _ _ _ _ (by decide)).trans hsp1
  refine armCallReg_spec (s := s₂) (by decide) h3 (by rwa [dmem_wr, hdm1, hsp2])
    fun s' hsp' hfr3 hra' hm' => hk s' (by rwa [hsp2] at hsp') ?_
      (by
        rw [show (armCallReg (.reg .X16)).length = 1 from rfl, Nat.add_assoc] at hra'
        rwa [show (armFrameLarge.callTable tblName (.reg .X9)).length = 4 from rfl])
      (by simpa [get_wr_same] using hm')
  refine armFrame_upd_regs (fun r₀ hr₀ => (hfr3.1 r₀ hr₀).trans ?_) (Or.inl rfl)
  exact (get_wr_of_ne _ _ _ _ (fun e => hr₀ (by simp [e, armScratch]))).trans
    (hfr1.1 r₀ (fun e => hr₀ (by simp at e; simp [e, armScratch])))

private theorem subs_lo_iff_lt (idx : BitVec 32) {bound : Nat} (hb : bound < 4096) :
    CondCode.LO.interp (StatusFlags.subs (idx.setWidth 64 - BitVec.ofNat 64 bound)
      (idx.setWidth 64) (BitVec.ofNat 64 bound)) = decide (idx.toNat < bound) := by
  have hidx : (idx.setWidth 64).toNat = idx.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))
  have hbd : (BitVec.ofNat 64 bound).toNat = bound := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide))
  dsimp only [CondCode.interp, StatusFlags.subs, StatusFlags.from_result, BitVec.unsigned]
  simp only [hidx, hbd]
  by_cases hlt : idx.toNat < bound
  · have hne : (((idx.setWidth 64 - BitVec.ofNat 64 bound).toNat : Int) ==
        (idx.toNat : Int) - (bound : Int)) = false := by
      simp only [beq_eq_false_iff_ne]
      intro heq
      have hneg : (idx.toNat : Int) - (bound : Int) < 0 := by
        rw [← Int.sub_self (bound : Int)]
        exact Int.sub_lt_sub_right (Int.ofNat_lt.mpr hlt) _
      exact Int.not_lt.mpr (heq ▸ Int.natCast_nonneg _) hneg
    rw [hne, decide_eq_true hlt]; rfl
  · have hge : bound ≤ idx.toNat := Nat.not_lt.mp hlt
    have hsub : (idx.setWidth 64 - BitVec.ofNat 64 bound).toNat = idx.toNat - bound := by
      have hle : BitVec.ofNat 64 bound ≤ idx.setWidth 64 :=
        BitVec.le_def.mpr (by rw [hidx, hbd]; exact hge)
      rw [BitVec.toNat_sub_of_le hle, hidx, hbd]
    have heq : (((idx.setWidth 64 - BitVec.ofNat 64 bound).toNat : Int) ==
        (idx.toNat : Int) - (bound : Int)) = true := by
      simp only [beq_iff_eq, hsub, Int.ofNat_sub hge]
    rw [heq, decide_eq_false hlt]; rfl

/-- **SFI Bounds-Clamped Large-Code-Model Indirect Call (`IC-4e`):** for `1 ≤ bound < 4096` and ANY
`idx : BitVec 32`, executes branchlessly (`CMP` + `CSEL LO` + `ADRP` + `ADD :lo12:` + `ADD LSL #2`
+ `BLR`) and jumps to `tblName + 4 * (if idx.toNat < bound then idx.toNat else 0)` under the exact
same frame/clobber contract (using only scratch `x16`, `x17` and flags). -/
public theorem armCallTableLargeSfi_spec {h : Host} {k bound : Nat} {tblName : Sym} {r : Reg}
    {idx : BitVec 32} {s : MachineData} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hr : r ≠ .SP ∧ r ∉ armScratch) (hbLo : 1 ≤ bound) (hbHi : bound < 4096)
    (hc : (armCallTableLargeSfi tblName bound r).IsInfixAt Host.prog k)
    (hidx : AbiGprHolds (get s r) i32 idx)
    (hmem : s.dmem =⋆ region (get s .SP - 0#64) 0 ⋆ G)
    (hk : ∀ s' : MachineData, get s' .SP = get s .SP - 0#64 →
      armMach.Frame armCondReads s s' (.SP :: [.reg .X30] ++ armScratch) [] maskAll →
      get s' (.reg .X30) =
        (Host.addrOf (k + (armCallTableLargeSfi tblName bound r).length)).toBitVec →
      (s'.dmem =⋆ region (get s' .SP) 0 ⋆ G) →
      Eventually (step1 Host.exe) post
        ⟨s', Int64.ofBitVec ((hostLabel h tblName).toBitVec +
          BitVec.ofNat 64 (4 * (if idx.toNat < bound then idx.toNat else 0)))⟩) :
    armMach.Run h k s post := by
  cases r with
  | SP => exact absurd rfl hr.1
  | reg x =>
    letI := h
    have hsplit : armCallTableLargeSfi tblName bound (.reg x) =
        [ins (.SUBS_e (xzr .W64) (.low (.reg x) .W64)
            (.imm { imm := .int64 (Int64.ofNat bound), shift := .S0 })),
         ins (.CSEL (zr .X17 .W64) (zr x .W64) (xzr .W64) .LO)] ++
          (armSymAddr .X16 tblName ++
            [ins (.ADD_s (zr .X16 .W64) (zr .X16 .W64)
                { reg := zr .X17 .W64, amount := 2, shift := .LSL }),
             ins (.BLR (zr .X16 .W64))]) := rfl
    obtain ⟨h01, h25⟩ := (hsplit ▸ hc).append
    obtain ⟨h23, h45⟩ := h25.append
    have h0 : Host.prog[k]? = some (ins (.SUBS_e (xzr .W64) (.low (.reg x) .W64)
        (.imm { imm := .int64 (Int64.ofNat bound), shift := .S0 }))) := by
      simpa using List.isInfixAt_iff_getElem?.mp h01 0 (by simp)
    have h1 : Host.prog[k + 1]? = some (ins (.CSEL (zr .X17 .W64) (zr x .W64) (xzr .W64) .LO)) :=
      List.isInfixAt_iff_getElem?.mp h01 1 (by simp)
    have h4 : Host.prog[k + 4]? = some (ins (.ADD_s (zr .X16 .W64) (zr .X16 .W64)
        { reg := zr .X17 .W64, amount := 2, shift := .LSL })) := by
      simpa [armSymAddr, Nat.add_assoc] using List.isInfixAt_iff_getElem?.mp h45 0 (by simp)
    have h5 : (armCallReg (.reg .X16)).IsInfixAt Host.prog (k + 5) :=
      List.isInfixAt_singleton.mpr (by
        simpa [armSymAddr, Nat.add_assoc] using List.isInfixAt_iff_getElem?.mp h45 1 (by simp))
    let clamped : Nat := if idx.toNat < bound then idx.toNat else 0
    have hclLt : clamped < bound := by
      dsimp only [clamped]; split
      · assumption
      · exact hbLo
    have hxVal : (s.regs.getXReg x).toBitVec = idx.setWidth 64 := hidx.2
    refine Host.eventually_of_interp_cps h0 ?_
    simp only [t_step_simp, Reg64s.getRegOrSp_reg64, RegWidth.bits, ofInt_toInt_ofNat, hxVal]
    change Eventually (step1 Host.exe) post ⟨{ s with status := _ }, Host.addrOf (k + 1)⟩
    refine Host.eventually_of_interp_cps h1 ?_
    simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq, hxVal,
      subs_lo_iff_lt idx hbHi]
    have hclBv : (if decide (idx.toNat < bound) = true then idx.setWidth 64 else 0#64) =
        BitVec.ofNat 64 clamped := by
      by_cases hlt : idx.toNat < bound
      · simp only [clamped, hlt, decide_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth]
      · simp only [clamped, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hclBv]
    let st1 := StatusFlags.subs (idx.setWidth 64 - BitVec.ofNat 64 bound)
        (idx.setWidth 64) (BitVec.ofNat 64 bound)
    let s₂ := wr { s with status := st1 } .X17 (BitVec.ofNat 64 clamped)
    have h23' : (armSymAddr .X16 tblName).IsInfixAt Host.prog (k + 2) := by
      simpa using h23
    refine armSymAddr_spec (s := s₂) h23' fun s₃ ⟨hx16, hdm3⟩ hfr3 => ?_
    have hsp3 : get s₃ .SP = get s .SP :=
      (hfr3.1 .SP (by simp)).trans (get_wr_of_ne _ .X17 _ .SP (by decide))
    have hx17 : (s₃.regs.getXReg .X17).toBitVec = BitVec.ofNat 64 clamped :=
      (hfr3.1 (.reg .X17) (by simp)).trans (get_wr_same _ _ _)
    have h4' : Host.prog[k + 2 + (armSymAddr .X16 tblName).length]? =
        some (ins (.ADD_s (zr .X16 .W64) (zr .X16 .W64)
          { reg := zr .X17 .W64, amount := 2, shift := .LSL })) := by
      simpa [armSymAddr, Nat.add_assoc] using h4
    refine Host.eventually_of_interp_cps h4' ?_
    simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
    rw [show (Int64.toInt 2).toNat = 2 from rfl, hx17,
        show (s₃.regs.getXReg .X16).toBitVec = (hostLabel h tblName).toBitVec from hx16,
        show BitVec.ofNat 64 clamped <<< 2 = BitVec.ofNat 64 (4 * clamped) by
          apply BitVec.eq_of_toNat_eq
          have hcl64 : clamped < 2 ^ 64 := Nat.lt_trans (Nat.lt_trans hclLt hbHi) (by decide)
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hcl64, Nat.shiftLeft_eq, Nat.mul_comm]]
    let s₄ := wr s₃ .X16 ((hostLabel h tblName).toBitVec + BitVec.ofNat 64 (4 * clamped))
    have hsp4 : get s₄ .SP = get s .SP := (get_wr_of_ne _ _ _ _ (by decide)).trans hsp3
    have h5' : (armCallReg (.reg .X16)).IsInfixAt Host.prog
        (k + 2 + (armSymAddr .X16 tblName).length + 1) := by
      simpa [armSymAddr, Nat.add_assoc] using h5
    refine armCallReg_spec (s := s₄) (by decide) h5' (by rwa [dmem_wr, hdm3, hsp4])
      fun s' hsp' hfr5 hra' hm' => hk s' (by rwa [hsp4] at hsp') ?_
        (by
          rw [show (armCallReg (.reg .X16)).length = 1 from rfl,
              show (armSymAddr .X16 tblName).length = 2 from rfl] at hra'
          simpa [armCallTableLargeSfi, armCallTableLargeSfiIns, emitClean, Nat.add_assoc]
            using hra')
        (by simpa [get_wr_same] using hm')
    refine armFrame_upd_regs (fun r₀ hr₀ => (hfr5.1 r₀ hr₀).trans ?_) (Or.inl rfl)
    exact (get_wr_of_ne _ _ _ _ (fun e => hr₀ (by simp [e, armScratch]))).trans
      ((hfr3.1 r₀ (fun e => hr₀ (by simp at e; simp [e, armScratch]))).trans
        (get_wr_of_ne _ _ _ _ (fun e => hr₀ (by simp [e, armScratch]))))

/-- In-bounds specialization of `armCallTableLargeSfi_spec`: when `idx.toNat < bound`, jumps to
exact slot `tblName + 4 * idx.toNat`. -/
public theorem armCallTableLargeSfi_inBounds_spec {h : Host} {k bound : Nat} {tblName : Sym}
    {r : Reg} {idx : BitVec 32} {s : MachineData} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hr : r ≠ .SP ∧ r ∉ armScratch) (hbHi : bound < 4096) (hLt : idx.toNat < bound)
    (hc : (armCallTableLargeSfi tblName bound r).IsInfixAt Host.prog k)
    (hidx : AbiGprHolds (get s r) i32 idx)
    (hmem : s.dmem =⋆ region (get s .SP - 0#64) 0 ⋆ G)
    (hk : ∀ s' : MachineData, get s' .SP = get s .SP - 0#64 →
      armMach.Frame armCondReads s s' (.SP :: [.reg .X30] ++ armScratch) [] maskAll →
      get s' (.reg .X30) =
        (Host.addrOf (k + (armCallTableLargeSfi tblName bound r).length)).toBitVec →
      (s'.dmem =⋆ region (get s' .SP) 0 ⋆ G) →
      Eventually (step1 Host.exe) post
        ⟨s', Int64.ofBitVec ((hostLabel h tblName).toBitVec + BitVec.ofNat 64 (4 * idx.toNat))⟩) :
    armMach.Run h k s post := by
  refine armCallTableLargeSfi_spec hr (Nat.lt_of_le_of_lt (Nat.zero_le _) hLt) hbHi hc hidx hmem ?_
  simpa [hLt] using hk

/-- Out-of-bounds SFI clamping theorem (`IC-4e`): when `bound ≤ idx.toNat`, `armCallTableLargeSfi`
branchlessly clamps to slot `0` (`tblName + 0`), never escaping `[tblName, tblName + 4 * bound)`. -/
public theorem armCallTableLargeSfi_oob_clamped_spec {h : Host} {k bound : Nat} {tblName : Sym}
    {r : Reg} {idx : BitVec 32} {s : MachineData} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hr : r ≠ .SP ∧ r ∉ armScratch) (hbLo : 1 ≤ bound) (hbHi : bound < 4096)
    (hOob : bound ≤ idx.toNat)
    (hc : (armCallTableLargeSfi tblName bound r).IsInfixAt Host.prog k)
    (hidx : AbiGprHolds (get s r) i32 idx)
    (hmem : s.dmem =⋆ region (get s .SP - 0#64) 0 ⋆ G)
    (hk : ∀ s' : MachineData, get s' .SP = get s .SP - 0#64 →
      armMach.Frame armCondReads s s' (.SP :: [.reg .X30] ++ armScratch) [] maskAll →
      get s' (.reg .X30) =
        (Host.addrOf (k + (armCallTableLargeSfi tblName bound r).length)).toBitVec →
      (s'.dmem =⋆ region (get s' .SP) 0 ⋆ G) →
      Eventually (step1 Host.exe) post
        ⟨s', Int64.ofBitVec ((hostLabel h tblName).toBitVec + BitVec.ofNat 64 (4 * 0))⟩) :
    armMach.Run h k s post := by
  refine armCallTableLargeSfi_spec hr hbLo hbHi hc hidx hmem ?_
  have hnot : ¬ (idx.toNat < bound) := Nat.not_lt.mpr hOob
  simpa [hnot] using hk

/-! ## 5. `armFrameSpec : FrameTarget armMach armFrame armCondReads` -/

private theorem armLeaveFrame_upd {saved : List Reg} {s s' : MachineData}
    (hx' : ∀ x, .reg x ∉ saved ++ [.reg .X30] → x ≠ .X16 → x ≠ .X17 →
      get s' (.reg x) = get s (.reg x)) (hst' : s'.status = s.status) :
    armMach.Frame armCondReads s s' (saved ++ (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch))
      [] maskNone := armFrame_upd_regs2 (fun r hr => by cases r with
    | SP => exact absurd (List.mem_append_right _ List.mem_cons_self) hr
    | reg x =>
      have hnr : .reg x ∉ saved ++ [.reg .X30] := fun hm => by
        rcases List.mem_append.mp hm with hs | hx
        · exact hr (List.mem_append_left _ hs)
        · simp only [List.mem_singleton] at hx; cases hx
          exact hr (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)))
      have hsc (y : XReg) (hy : .reg y ∈ armScratch) : x ≠ y := fun e => by
        subst e; exact hr
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hy)))
      exact hx' x hnr (hsc .X16 (by simp [armScratch])) (hsc .X17 (by simp [armScratch])))
    (Or.inr hst')

private theorem armFrame_split_pad (sp' : BitVec 64) {tot sz : Nat} (hge : 8 * tot + 8 ≤ sz)
    (hF : sz ≤ 2 ^ 64) : region sp' sz = (region sp' (8 * tot + 8) ⋆
      region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8)) := by
  have hfit : 8 * tot + 8 + (sz - (8 * tot + 8)) ≤ 2 ^ 64 := by
    rw [Nat.add_sub_of_le hge]; exact hF
  have hs := region_split (a := sp') (n1 := 8 * tot + 8) (n2 := sz - (8 * tot + 8)) hfit
  rwa [Nat.add_sub_of_le hge, show sp' + BitVec.ofNat 64 (8 * tot + 8) =
    sp' + BitVec.ofNat 64 (8 * tot) + 8#64 by rw [BitVec.ofNat_add, BitVec.add_assoc],
    Nat.sub_add_eq] at hs

private theorem armFrame_split_2 (sp' : BitVec 64) {n1 n2 tot : Nat} (hsum : n1 + n2 = 8 * tot + 8)
    (hF : 8 * tot + 8 ≤ 2 ^ 64) :
    region sp' (8 * tot + 8) = (region sp' n1 ⋆ region (sp' + BitVec.ofNat 64 n1) n2) := by
  have hs := region_split (a := sp') (n1 := n1) (n2 := n2) (hsum.symm ▸ hF); rwa [hsum] at hs

private theorem armFrame_map_ra (saved : List Reg) (s₀ : MachineData) (ra : Int64)
    (hcs : ∀ r ∈ saved, r ≠ XRegOrSp.reg .X30) :
    (saved ++ [XRegOrSp.reg .X30]).map (get (wr s₀ .X30 ra.toBitVec)) =
      saved.map (get s₀) ++ [ra.toBitVec] := by
  rw [List.map_append, List.map_singleton,
    List.map_congr_left fun r hr => get_wr_of_ne s₀ .X30 _ r (hcs r hr)]
  simp [get_wr_same]

private theorem armFrame_bounds (nslots : Nat) (saved : List Reg)
    (hF : armFrameSize (nslots + saved.length) ≤ 2 ^ 64) :
    8 * (nslots + saved.length) + 8 ≤ 2 ^ 64 ∧
    8 * nslots + 8 * (saved ++ [XRegOrSp.reg .X30]).length = 8 * (nslots + saved.length) + 8 := by
  have hge := armFrameSize_ge (nslots + saved.length)
  refine ⟨Nat.le_trans hge hF, ?_⟩
  rw [List.length_append, List.length_singleton, Nat.mul_succ, Nat.mul_add, Nat.add_assoc]

private theorem armCsRegs_info {saved : List Reg} (hnd : saved.Nodup)
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    (∀ r ∈ saved, r ≠ XRegOrSp.reg .X30) ∧ (saved ++ [XRegOrSp.reg .X30]).Nodup ∧
    (∀ r ∈ saved ++ [XRegOrSp.reg .X30], r ≠ .SP ∧ r ∉ armScratch) := by
  have hne : ∀ r ∈ saved, r ≠ XRegOrSp.reg .X30 := fun r hr e => by
    subst e; have := hsub _ hr; simp at this
  refine ⟨hne, List.nodup_append.mpr ⟨hnd, by simp, fun a ha b hb e => ?_⟩, armCsRegs_ok hsub⟩
  simp only [List.mem_singleton] at hb; subst hb; exact hne a ha e

private theorem armRegs_cases {saved : List Reg} (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    (saved = [] ∧ saved ++ [XRegOrSp.reg .X30] = [XRegOrSp.reg .X30]) ∨
    (∃ (r1 r2 : XReg) (rest : List Reg),
      saved ++ [XRegOrSp.reg .X30] = .reg r1 :: .reg r2 :: rest) := by
  cases saved with | nil => exact Or.inl ⟨rfl, rfl⟩ | cons a saved' =>
    have ha := hsub a List.mem_cons_self
    cases a with | SP => simp at ha | reg r1 =>
      have htail : ∀ r ∈ saved' ++ [XRegOrSp.reg .X30], r ≠ .SP := fun r hr =>
        (armCsRegs_ok (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) r hr).1
      cases h : saved' ++ [XRegOrSp.reg .X30] with
      | nil => simp at h
      | cons b rest =>
        cases b with
        | SP => exact absurd rfl (htail .SP (h ▸ List.mem_cons_self))
        | reg r2 => exact Or.inr ⟨r1, r2, rest, by simp [h]⟩

private theorem armRegs_cons {saved : List Reg} (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    ∃ (r1 : XReg) (rest : List Reg), saved ++ [XRegOrSp.reg .X30] = .reg r1 :: rest := by
  rcases armRegs_cases hsub with ⟨_, h⟩ | ⟨r1, r2, rest, h⟩
  · exact ⟨.X30, [], h⟩
  · exact ⟨r1, .reg r2 :: rest, h⟩

private theorem armEnter_frame {s s' : MachineData}
    (hx : ∀ x, x ≠ .X16 → x ≠ .X17 → s'.regs.getXReg x = s.regs.getXReg x)
    (hst : s'.status = s.status) :
    armMach.Frame armCondReads s s' (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch)
      [] maskNone :=
  armFrame_upd_regs2 (armKeep_regs _ (fun e => absurd List.mem_cons_self e) (fun x hx' =>
    hx x (fun e => hx' (by simp [e, armScratch])) (fun e => hx' (by simp [e, armScratch]))))
    (Or.inr hst)

private abbrev EnterPost (sz : Nat) (regBase : BitVec 64) (regs : List Reg)
    (Rest : Mem 64 → Prop) (s s' : MachineData) : Prop :=
  s'.regs.SP = UInt64.ofBitVec (get s .SP - BitVec.ofNat 64 sz) ∧
  (∀ x, x ≠ .X16 → x ≠ .X17 → s'.regs.getXReg x = s.regs.getXReg x) ∧
  s'.status = s.status ∧ (array64 regBase (regs.map (get s)) ⋆ Rest) s'.dmem

private theorem armEnter_sub_wp [Host] (idx sz : Nat) (regs : List Reg) {Rest : Mem 64 → Prop}
    (s : MachineData) (hlen : 8 * idx + 8 * regs.length ≤ 2 ^ 64)
    (hregs : ∀ r ∈ regs, r ≠ .SP ∧ r ∉ armScratch)
    (hal' : (get s .SP - BitVec.ofNat 64 sz).toNat % 16 = 0)
    (hm : (region (get s .SP - BitVec.ofNat 64 sz + BitVec.ofNat 64 (8 * idx)) (8 * regs.length) ⋆
      Rest) s.dmem) : _root_.Program.wp (emitClean (armSubSpIns sz ++ armSaveRegsIns idx regs))
      (EnterPost sz (get s .SP - BitVec.ofNat 64 sz + BitVec.ofNat 64 (8 * idx)) regs Rest s)
      (fun _ _ => False) s := by
  rw [emitClean_append]; refine armWp_append (by simpa [armSubSp] using armSpOp_wp true sz s) ?_
  rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
  have hsp₁ : get s₁ .SP = get s .SP - BitVec.ofNat 64 sz := by simp [get_sp, hsp1]
  refine armWp_mono (armSaveRegs_wp idx regs s₁ hlen (fun r hr => (hregs r hr).2)
    (hsp₁ ▸ hal') (by rw [hsp₁, hd1]; exact hm)) ?_; rintro s' ⟨hsp2, hx2, hst2, hd2⟩
  rw [hsp₁, arm_map_get_eq hregs (fun x h16 _ => hx1 x h16)] at hd2
  exact ⟨hsp2.trans hsp1, fun x h16 h17 => (hx2 x h16 h17).trans (hx1 x h16), hst2.trans hst1, hd2⟩

private theorem armFrame_tail_pad_split (a : BitVec 64) (ns : Nat) (hF : armFrameSize ns ≤ 2 ^ 64) :
    (region (a + 8#64) (8 * ns) ⋆
      region (a + BitVec.ofNat 64 (8 * ns) + 8#64) (armFrameSize ns - 8 * ns - 8)) =
    (region (a + 8#64) 8 ⋆ region (a + 16#64) (armFrameSize ns - 16)) := by
  have hge := armFrameSize_ge ns
  have h16 : 16 ≤ armFrameSize ns := by
    dsimp [armFrameSize]
    have h1 : 1 ≤ (8 * ns + 8 + 15) / 16 :=
      Nat.div_pos (Nat.le_trans (by decide) (Nat.le_add_left (8 + 15) (8 * ns))) (by decide)
    exact Nat.mul_le_mul_right 16 h1
  have hsub8 : 8 * ns + (armFrameSize ns - 8 * ns - 8) = armFrameSize ns - 8 := by
    rw [Nat.sub_right_comm, Nat.add_sub_of_le (Nat.le_sub_of_add_le hge)]
  have hsub16 : 8 + (armFrameSize ns - 16) = armFrameSize ns - 8 := by
    rw [show armFrameSize ns - 16 = armFrameSize ns - 8 - 8 from (Nat.sub_add_eq _ 8 8).symm,
      Nat.add_sub_of_le (Nat.le_sub_of_add_le h16)]
  have hfit : armFrameSize ns - 8 ≤ 2 ^ 64 := Nat.le_trans (Nat.sub_le _ _) hF
  rw [show a + BitVec.ofNat 64 (8 * ns) + 8#64 = a + 8#64 + BitVec.ofNat 64 (8 * ns) by
      rw [BitVec.add_assoc, BitVec.add_comm _ 8#64, ← BitVec.add_assoc],
    ← region_split (hsub8.symm ▸ hfit), hsub8.trans hsub16.symm, region_split (hsub16.symm ▸ hfit),
    show a + 8#64 + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl]

private theorem armEnter_stpPre2_wp [Host] (x1 : XRegOrXzr) (r2 : XReg) (rest : List Reg) (sz : Nat)
    {Cell0 Rest : Mem 64 → Prop} (s : MachineData) (hrest : ∀ r ∈ rest, r ≠ .SP ∧ r ∉ armScratch)
    (hlen : 8 * (rest.length + 2) ≤ 2 ^ 64) (hal : (get s .SP).toNat % 16 = 0)
    (hal' : (get s .SP - BitVec.ofNat 64 sz).toNat % 16 = 0)
    (hcell : ∀ m, cell64 (get s .SP - BitVec.ofNat 64 sz) (s.regs.getRegOrZr64 x1) m → Cell0 m)
    (hm : (region (get s .SP - BitVec.ofNat 64 sz) 8 ⋆
      (region (get s .SP - BitVec.ofNat 64 sz + 8#64) 8 ⋆
        (region (get s .SP - BitVec.ofNat 64 sz + 16#64) (8 * rest.length) ⋆ Rest))) s.dmem) :
    _root_.Program.wp (emitClean (armStpPreSpI x1 (.reg r2) sz :: armSaveRegsIns 2 rest))
      (fun s' => s'.regs.SP = UInt64.ofBitVec (get s .SP - BitVec.ofNat 64 sz) ∧
        (∀ x, x ≠ .X16 → x ≠ .X17 → s'.regs.getXReg x = s.regs.getXReg x) ∧
        s'.status = s.status ∧ (Cell0 ⋆ cell64 (get s .SP - BitVec.ofNat 64 sz + 8#64)
          (get s (.reg r2)) ⋆ array64 (get s .SP - BitVec.ofNat 64 sz + 16#64)
          (rest.map (get s)) ⋆ Rest) s'.dmem) (fun _ _ => False) s := by
  simp only [emitClean, List.map_cons]
  refine armWp_cons (armStpPreSp_wp x1 (.reg r2) sz s hal hm) ?_
  rintro s₁ ⟨hsp1, hx1, hst1, hd1⟩
  have hsp₁ : get s₁ .SP = get s .SP - BitVec.ofNat 64 sz := by simp [get_sp, hsp1]
  have hd1m := sep_mono hcell hd1
  refine armWp_mono (armSaveRegs_wp 2 rest s₁
    (R := Cell0 ⋆ cell64 (get s .SP - BitVec.ofNat 64 sz + 8#64) (get s (.reg r2)) ⋆ Rest)
    (by rw [Nat.mul_add, Nat.add_comm] at hlen; exact hlen)
    (fun r hr => (hrest r hr).2) (hsp₁ ▸ hal')
    (by rw [hsp₁, show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl]; fperm hd1m)) ?_
  rintro s' ⟨hsp2, hx2, hst2, hd2⟩
  rw [hsp₁, arm_map_get_eq hrest (fun x _ _ => hx1 x),
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] at hd2
  exact ⟨hsp2.trans hsp1, fun x h16 h17 => (hx2 x h16 h17).trans (hx1 x),
    hst2.trans hst1, by fperm hd2⟩

private theorem armEnterMatch_wp [Host] (ns : Nat) (saved : List Reg) {fb : List Instr}
    {G : Mem 64 → Prop} (s : MachineData) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved)
    (hsp : (get s .SP).toNat % 16 = 0) (hF : armFrameSize (ns + saved.length) ≤ 2 ^ 64)
    (hm : (region (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)))
        (8 * (saved ++ [XRegOrSp.reg .X30]).length) ⋆
      region (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) +
          BitVec.ofNat 64 (8 * (saved ++ [XRegOrSp.reg .X30]).length)) (8 * ns) ⋆
      region (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) +
          BitVec.ofNat 64 (8 * (ns + saved.length)) + 8#64)
        (armFrameSize (ns + saved.length) - 8 * (ns + saved.length) - 8) ⋆ G) s.dmem) :
    _root_.Program.wp (emitClean (match saved ++ [XRegOrSp.reg .X30] with
      | [.reg r1] => [armStpPreSpI (.reg r1) .XZR (armFrameSize (ns + saved.length))]
      | .reg r1 :: .reg r2 :: rest =>
          armStpPreSpI (.reg r1) (.reg r2) (armFrameSize (ns + saved.length)) ::
            armSaveRegsIns 2 rest
      | _ => fb))
      (EnterPost (armFrameSize (ns + saved.length))
        (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)))
        (saved ++ [XRegOrSp.reg .X30])
        (region (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) +
            BitVec.ofNat 64 (8 * (saved ++ [XRegOrSp.reg .X30]).length)) (8 * ns) ⋆
          region (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) +
              BitVec.ofNat 64 (8 * (ns + saved.length)) + 8#64)
            (armFrameSize (ns + saved.length) - 8 * (ns + saved.length) - 8) ⋆ G) s)
      (fun _ _ => False) s := by
  let tot := ns + saved.length; let sz := armFrameSize tot
  have hsp'_al := aligned16_sub hsp (armFrameSize_mod tot)
  have hregs_ok := armCsRegs_ok hsub; obtain ⟨htot8, _⟩ := armFrame_bounds ns saved hF
  rcases armRegs_cases hsub with ⟨rfl, hregs⟩ | ⟨r1, r2, rest, hregs⟩
  · simp only [List.nil_append, List.length_nil, Nat.add_zero, List.length_singleton,
      Nat.mul_one, emitClean, List.map_cons, List.map_nil] at hm ⊢
    have hF0 : armFrameSize ns ≤ 2 ^ 64 := by simpa using hF
    have hm0 : (region (get s .SP - BitVec.ofNat 64 (armFrameSize ns)) 8 ⋆
        (region (get s .SP - BitVec.ofNat 64 (armFrameSize ns) + 8#64) (8 * ns) ⋆
          region (get s .SP - BitVec.ofNat 64 (armFrameSize ns) + BitVec.ofNat 64 (8 * ns) + 8#64)
            (armFrameSize ns - 8 * ns - 8) ⋆ G)) s.dmem := by fperm hm
    rw [armFrame_tail_pad_split (get s .SP - BitVec.ofNat 64 (armFrameSize ns)) ns hF0] at hm0
    refine armWp_mono (armStpPreSp_wp (.reg .X30) .XZR (armFrameSize ns) (R := region (get s .SP -
      BitVec.ofNat 64 (armFrameSize ns) + 16#64) (armFrameSize ns - 16) ⋆ G)
      s hsp (by fperm hm0)) ?_
    rintro s' ⟨hsp', hx', hst', hd'⟩
    have hc : (cell64 (get s .SP - BitVec.ofNat 64 (armFrameSize ns)) (get s (.reg .X30)) ⋆
        (region (get s .SP - BitVec.ofNat 64 (armFrameSize ns) + 8#64) 8 ⋆
          (region (get s .SP - BitVec.ofNat 64 (armFrameSize ns) + 16#64)
            (armFrameSize ns - 16) ⋆ G))) s'.dmem :=
      sep_mono_r (fun _ => sep_mono (fun _ => cell64_region)) hd'
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, armFrame_tail_pad_split _ ns hF0]
    exact ⟨hsp', fun x _ _ => hx' x, hst', by
      simp only [List.map_cons, List.map_nil, array64_cons, array64_nil, sep_emp]; fperm hc⟩
  · have hrest : ∀ r ∈ rest, r ≠ .SP ∧ r ∉ armScratch := fun r hr =>
      hregs_ok r (hregs ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    have hlenR : saved.length + 1 = rest.length + 2 := by
      have h := congrArg List.length hregs; simpa [List.length_append, List.length_cons] using h
    have hrestLen8 : 8 * (rest.length + 2) ≤ 2 ^ 64 := by
      rw [← hlenR, Nat.mul_succ]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_add_left _ ns)) 8)
        htot8
    have hmul2 : 8 * (rest.length + 2) = 8 + (8 + 8 * rest.length) := by
      rw [Nat.mul_add, Nat.add_comm _ (8 * 2), show 8 * 2 = 8 + 8 from rfl, Nat.add_assoc]
    rw [show saved ++ [XRegOrSp.reg .X30] = .reg r1 :: .reg r2 :: rest from hregs,
      show (XRegOrSp.reg r1 :: XRegOrSp.reg r2 :: rest).length = rest.length + 2 from rfl] at hm ⊢
    rw [show region (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)))
        (8 * (rest.length + 2)) =
      (region (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length))) 8 ⋆
        (region (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) + 8#64) 8 ⋆
          region (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) + 16#64)
            (8 * rest.length))) from by
      rw [hmul2, region_split (hmul2 ▸ hrestLen8),
        region_split (Nat.le_trans (Nat.le_add_left _ 8) (hmul2 ▸ hrestLen8)),
        show BitVec.ofNat 64 8 = 8#64 from rfl,
        show get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) + 8#64 + 8#64 =
          get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) + 16#64 by
          rw [BitVec.add_assoc]; rfl]] at hm
    refine armWp_mono (armEnter_stpPre2_wp (.reg r1) r2 rest (armFrameSize (ns + saved.length))
      (Cell0 := cell64 (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)))
        (s.regs.getRegOrZr64 (.reg r1)))
      (Rest := region (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) +
          BitVec.ofNat 64 (8 * (rest.length + 2))) (8 * ns) ⋆
        region (get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) +
          BitVec.ofNat 64 (8 * (ns + saved.length)) + 8#64)
          (armFrameSize (ns + saved.length) - 8 * (ns + saved.length) - 8) ⋆ G)
      s hrest hrestLen8 hsp hsp'_al (fun _ m => m) (by fperm hm)) ?_
    rintro s' ⟨a, b, c, hd⟩; refine ⟨a, b, c, ?_⟩
    simp only [List.map_cons, array64_cons, show s.regs.getRegOrZr64 (.reg r1) = get s (.reg r1) by
      simp [Reg64s.getRegOrZr64, get_reg]] at hd ⊢
    rw [show get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) + 8 + 8 =
      get s .SP - BitVec.ofNat 64 (armFrameSize (ns + saved.length)) + 16#64 by wnf_omega]
    fperm hd

private theorem armEnter_fin_core {sz : Nat} {saved : List Reg} {csBase : BitVec 64}
    {ra : Int64} {s s' : MachineData} {Rest : Mem 64 → Prop} (hra : armFramePreds.raReg s ra)
    (h : EnterPost sz csBase (saved ++ [XRegOrSp.reg .X30]) Rest s s') :
    get s' .SP = get s .SP - BitVec.ofNat 64 sz ∧ (s'.dmem =⋆ array64 csBase (saved.map (get s)) ⋆
      cell64 (csBase + BitVec.ofNat 64 (8 * saved.length)) ra.toBitVec ⋆ Rest) ∧
    armMach.Frame armCondReads s s' (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) []
      maskNone := by
  rcases h with ⟨hsp', hx', hst', hd'⟩
  rw [List.map_append, List.map_singleton, array64_append] at hd'
  simp only [List.length_map, array64_cons, array64_nil, sep_emp, show get s (.reg .X30) =
    ra.toBitVec from hra] at hd'
  exact ⟨by simp [get_sp, hsp'], by fperm hd', armEnter_frame hx' hst'⟩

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
  let tot := nslots + saved.length; let sz := armFrameSize tot
  let sp' := get s .SP - BitVec.ofNat 64 sz; let regs := saved ++ [XRegOrSp.reg .X30]
  have hge := armFrameSize_ge tot; have hsp'_al := aligned16_sub hsp (armFrameSize_mod tot)
  have hregs_ok := armCsRegs_ok hsub; obtain ⟨htot8, hsum⟩ := armFrame_bounds nslots saved hF
  have hreg_all : s.dmem =⋆ region sp' (8 * nslots) ⋆
      region (sp' + BitVec.ofNat 64 (8 * nslots)) (8 * regs.length) ⋆
      region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G := by
    dsimp only [armFramePreds] at hm
    rw [region_zero, emp_sep, armFrame_split_pad sp' hge hF, armFrame_split_2 sp' hsum htot8] at hm
    dsimp only [sp', sz, tot] at hm ⊢; fperm hm
  have hfin : ∀ s' Rest, EnterPost sz (sp' + BitVec.ofNat 64 (8 * nslots)) regs Rest s s' →
      (Rest = region sp' (8 * nslots) ⋆
        region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G) →
      (get s' .SP = sp' ∧ (s'.dmem =⋆ region (get s' .SP) (8 * nslots) ⋆
        armFramePreds.CsFrame (get s .SP) ra nslots (saved.map (get s)) ⋆ G)) ∧
      armMach.Frame armCondReads s s' (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) []
        maskNone := by
    rintro s' Rest h' rfl
    obtain ⟨hspEq, hd', hfr⟩ := armEnter_fin_core hra h'
    rw [show sp' + BitVec.ofNat 64 (8 * nslots) + BitVec.ofNat 64 (8 * saved.length) =
      sp' + BitVec.ofNat 64 (8 * tot) by dsimp only [tot]; rw [Nat.mul_add, BitVec.ofNat_add,
        BitVec.add_assoc]] at hd'
    change get s' .SP = sp' at hspEq; refine ⟨⟨hspEq, ?_⟩, hfr⟩
    rw [hspEq]; dsimp only [armFramePreds, sp', sz, tot] at hd' ⊢; rw [List.length_map]
    fperm hd'
  apply armFallsTo_of_wp; dsimp only [armEnterFn, armEnterFnIns]; split
  · next hc1 =>
    have hns0 : nslots = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hc1; exact hc1.1
    subst hns0
    refine armWp_mono (armEnterMatch_wp 0 saved (G := G) s hsub hsp hF (by
      dsimp only [sp', sz, tot, regs] at hreg_all ⊢
      simp only [Nat.mul_zero, region_zero, emp_sep, BitVec.add_zero] at hreg_all ⊢
      fperm hreg_all)) ?_
    rintro s' ⟨a, b, c, hd⟩; refine hfin s' _ ⟨a, b, c, ?_⟩ rfl
    dsimp only [sp', sz, tot, regs] at hd ⊢
    simp only [Nat.mul_zero, region_zero, emp_sep, BitVec.add_zero] at hd ⊢
    fperm hd
  · split
    · next hc2 =>
      have hns1 : nslots = 1 := by simp only [Bool.and_eq_true, beq_iff_eq] at hc2; exact hc2.1.1
      subst hns1; rcases armRegs_cons hsub with ⟨r1, rest, hregs⟩; rw [hregs]
      have hlen1 : rest.length = saved.length := by
        have h := congrArg List.length hregs
        simp only [List.length_append, List.length_cons] at h
        exact Nat.succ.inj h.symm
      have hrestLen2 : 8 * (rest.length + 2) ≤ 2 ^ 64 := by
        rw [hlen1, show 8 * (saved.length + 2) = 8 * (1 + saved.length) + 8 by
          rw [Nat.add_comm 1, Nat.mul_succ, Nat.mul_succ]]
        exact htot8
      have hrestLen1 : 8 + 8 * rest.length ≤ 2 ^ 64 := by
        have hle : 8 + 8 * rest.length ≤ 8 * (rest.length + 2) := by
          rw [Nat.mul_add, Nat.add_comm (8 * rest.length)]
          exact Nat.add_le_add_right (by decide : 8 ≤ 8 * 2) _
        exact Nat.le_trans hle hrestLen2
      refine armWp_mono (armEnter_stpPre2_wp .XZR r1 rest sz
        (Cell0 := region (get s .SP - BitVec.ofNat 64 sz) 8)
        (Rest := region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G) s
        (fun r hr => hregs_ok r (hregs ▸ List.mem_cons_of_mem _ hr))
        hrestLen2 hsp hsp'_al (fun _ => cell64_region) (by
          dsimp only [sp', sz, tot, regs] at hreg_all htot8 ⊢
          rw [Nat.mul_one, show regs.length = rest.length + 1 by simp [regs, hlen1],
            show 8 * (rest.length + 1) = 8 + 8 * rest.length by rw [Nat.mul_succ, Nat.add_comm],
            region_split hrestLen1, show BitVec.ofNat 64 8 = 8#64 from rfl,
            show get s .SP - BitVec.ofNat 64 (armFrameSize (1 + saved.length)) + 8#64 + 8#64 =
              get s .SP - BitVec.ofNat 64 (armFrameSize (1 + saved.length)) + 16#64 by
              rw [BitVec.add_assoc]; rfl] at hreg_all
          fperm hreg_all)) ?_
      rintro s' ⟨a, b, c, hd⟩; refine hfin s' _ ⟨a, b, c, ?_⟩ rfl
      dsimp only [sp', sz, tot, regs] at hd ⊢; rw [hregs]
      simp only [List.map_cons, array64_cons, Nat.mul_one] at hd ⊢
      rw [show get s .SP - BitVec.ofNat 64 (armFrameSize (1 + saved.length)) + 8#64 + 8 =
        get s .SP - BitVec.ofNat 64 (armFrameSize (1 + saved.length)) + 16#64 by
        rw [BitVec.add_assoc]; rfl]
      fperm hd
    · exact armWp_mono (armEnter_sub_wp nslots sz regs s (hsum.symm ▸ htot8)
        hregs_ok hsp'_al (Rest := region sp' (8 * nslots) ⋆ region (sp' + BitVec.ofNat 64 (8 * tot)
          + 8#64) (sz - 8 * tot - 8) ⋆ G)
        (by dsimp only [sp', sz, tot] at hreg_all ⊢; fperm hreg_all))
        (fun s' hs' => hfin s' _ hs' rfl)

private abbrev LeavePost (sz : Nat) (regs : List Reg) (s₀ s s' : MachineData) : Prop :=
  s'.regs.SP = UInt64.ofBitVec (get s .SP + BitVec.ofNat 64 sz) ∧
  (∀ r ∈ regs, get s' r = get s₀ r) ∧
  (∀ x, .reg x ∉ regs → x ≠ .X16 → x ≠ .X17 → get s' (.reg x) = get s (.reg x)) ∧
  s'.status = s.status ∧ s'.dmem = s.dmem

private theorem armLeave_fin {nslots : Nat} {saved : List Reg} {s₀ s s' : MachineData}
    {ra : Int64} {G : Mem 64 → Prop} (hcs : ∀ r ∈ saved, r ≠ XRegOrSp.reg .X30)
    (hback : (armFramePreds.RetAddr (get s .SP +
      BitVec.ofNat 64 (armFrameSize (nslots + saved.length))) ra ⋆
      region (get s .SP) (armFrameSize (nslots + saved.length)) ⋆ G) s.dmem)
    (hlp : LeavePost (armFrameSize (nslots + saved.length)) (saved ++ [XRegOrSp.reg .X30])
      (wr s₀ .X30 ra.toBitVec) s s') :
    (get s' .SP = get s .SP + BitVec.ofNat 64 (armFrameSize (nslots + saved.length)) ∧
      armFramePreds.raReg s' ra ∧ (∀ r ∈ saved, get s' r = get s₀ r) ∧
      (s'.dmem =⋆ armFramePreds.RetAddr (get s .SP +
        BitVec.ofNat 64 (armFrameSize (nslots + saved.length))) ra ⋆
        region (get s .SP) (armFrameSize (nslots + saved.length)) ⋆ G)) ∧
    armMach.Frame armCondReads s s'
      (saved ++ (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch)) [] maskNone := by
  rcases hlp with ⟨hsp', hres, hx', hst', hd'⟩
  refine ⟨⟨by simp [get_sp, hsp'], ?_, fun r hr => ?_, hd' ▸ hback⟩, armLeaveFrame_upd hx' hst'⟩
  · simpa [armFramePreds, get_wr_same] using
      hres (.reg .X30) (List.mem_append_right _ List.mem_cons_self)
  · rw [hres r (List.mem_append_left _ hr), get_wr_of_ne s₀ .X30 _ r (hcs r hr)]

private theorem armLeave_back_mem {tot sz n1 : Nat} {a1 a2 : BitVec 64}
    (ra : Int64) (G : Mem 64 → Prop) (xs : List (BitVec 64)) {s : MachineData}
    (hge : 8 * tot + 8 ≤ sz) (hF : sz ≤ 2 ^ 64) (hxs : 8 * xs.length ≤ 2 ^ 64)
    (h12 : (region a1 (8 * xs.length) ⋆ region a2 n1) = region (get s .SP) (8 * tot + 8))
    (hm : (array64 a1 xs ⋆ (region a2 n1 ⋆
      region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)) s.dmem) :
    (armFramePreds.RetAddr (get s .SP + BitVec.ofNat 64 sz) ra ⋆ region (get s .SP) sz ⋆ G)
      s.dmem := by
  have h1 : (region a1 (8 * xs.length) ⋆ (region a2 n1 ⋆
      region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)) s.dmem :=
    sep_mono (P' := region a1 (8 * xs.length)) (fun _ ha => array64_region hxs ha) hm
  have h2 : (region (get s .SP) (8 * tot + 8) ⋆
      (region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)) s.dmem := by
    rw [← h12]; fperm h1
  dsimp only [armFramePreds]; rw [region_zero, emp_sep, armFrame_split_pad (get s .SP) hge hF]
  fperm h2

private theorem armLeave_add_wp [Host] (idx sz : Nat) (regs : List Reg) {Rest : Mem 64 → Prop}
    (s₀' s : MachineData) (hnd : regs.Nodup) (hok : ∀ r ∈ regs, r ≠ .SP ∧ r ∉ armScratch)
    (hsp : (get s .SP).toNat % 16 = 0)
    (hm : (array64 (get s .SP + BitVec.ofNat 64 (8 * idx)) (regs.map (get s₀')) ⋆ Rest) s.dmem) :
    _root_.Program.wp (emitClean (armRestoreRegsIns idx regs ++ armAddSpIns sz))
      (LeavePost sz regs s₀' s) (fun _ _ => False) s := by
  rw [emitClean_append]; refine armWp_append (armRestoreRegs_wp idx regs s₀' s hnd hok hsp hm) ?_
  rintro s₁ ⟨hsp1, hres1, hx1, hst1, hd1⟩
  refine armWp_mono (by simpa [armAddSp] using armSpOp_wp false sz s₁) ?_
  rintro s' ⟨hsp2, hx2, hst2, hd2⟩
  refine ⟨by rw [hsp2, hsp1], fun r hr => ?_,
    fun x hnr h16 h17 => ?_, hst2.trans hst1, hd2.trans hd1⟩
  · cases r with | SP => exact absurd rfl (hok .SP hr).1 | reg x =>
    have h16 : x ≠ .X16 := fun e => (hok (.reg x) hr).2 (by simp [e, armScratch])
    rw [get_reg, hx2 x h16, ← get_reg, hres1 (.reg x) hr]
  · rw [get_reg, hx2 x h16, ← get_reg, hx1 x hnr h16 h17]

private theorem armLeave_ldpPost2_wp [Host] (rd1 rd2 : XReg) (rest : List Reg) (sz : Nat)
    (v1 v2 : BitVec 64) {Rest : Mem 64 → Prop} (s₀' s : MachineData) (hnd : rest.Nodup)
    (hok : ∀ r ∈ rest, r ≠ .SP ∧ r ∉ armScratch) (hr12 : rd1 ≠ rd2) (hr1 : .reg rd1 ∉ rest)
    (hr2 : .reg rd2 ∉ rest) (hsp : (get s .SP).toNat % 16 = 0)
    (hm : (cell64 (get s .SP) v1 ⋆ (cell64 (get s .SP + 8#64) v2 ⋆
      (array64 (get s .SP + 16#64) (rest.map (get s₀')) ⋆ Rest))) s.dmem) :
    _root_.Program.wp (emitClean (armRestoreRegsIns 2 rest ++ [armLdpPostSpI rd1 rd2 sz]))
      (fun s' => s'.regs.SP = UInt64.ofBitVec (get s .SP + BitVec.ofNat 64 sz) ∧
        get s' (.reg rd1) = v1 ∧ get s' (.reg rd2) = v2 ∧ (∀ r ∈ rest, get s' r = get s₀' r) ∧
        (∀ x, .reg x ∉ rest → x ≠ rd1 → x ≠ rd2 → x ≠ .X16 → x ≠ .X17 →
          get s' (.reg x) = get s (.reg x)) ∧ s'.status = s.status ∧ s'.dmem = s.dmem)
      (fun _ _ => False) s := by
  rw [emitClean_append]
  refine armWp_append (armRestoreRegs_wp 2 rest
    (R := cell64 (get s .SP) v1 ⋆ (cell64 (get s .SP + 8#64) v2 ⋆ Rest)) s₀' s hnd hok hsp
    (by rw [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl]; fperm hm)) ?_
  rintro s₁ ⟨hsp1, hres1, hx1, hst1, hd1⟩; simp only [emitClean, List.map_cons, List.map_nil]
  refine armWp_mono (armLdpPostSp_wp rd1 rd2 sz v1 v2 s₁ hr12 (hsp1 ▸ hsp)
    (by rw [hsp1, hd1]; exact hm)) ?_
  rintro s' ⟨hsp2, hrd1, hrd2, hx2, hst2, hd2⟩
  refine ⟨by rw [hsp2, hsp1], by simp [get_reg, hrd1], by simp [get_reg, hrd2], fun r hr => ?_,
    fun x hnr h1 h2 h16 h17 => ?_, hst2.trans hst1, hd2.trans hd1⟩
  · cases r with | SP => exact absurd rfl (hok .SP hr).1 | reg x =>
    rw [get_reg, hx2 x (fun e => hr1 (e ▸ hr)) (fun e => hr2 (e ▸ hr)), ← get_reg, hres1 _ hr]
  · rw [get_reg, hx2 x h1 h2, ← get_reg, hx1 x hnr h16 h17]

private theorem armLeaveMatch_wp [Host] (ns : Nat) (saved : List Reg) {fb : List Instr}
    {G : Mem 64 → Prop} (s₀' s : MachineData) (hnd : (saved ++ [XRegOrSp.reg .X30]).Nodup)
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) (hsp : (get s .SP).toNat % 16 = 0)
    (hF : armFrameSize (ns + saved.length) ≤ 2 ^ 64)
    (hm : (array64 (get s .SP) ((saved ++ [XRegOrSp.reg .X30]).map (get s₀')) ⋆
      region (get s .SP + BitVec.ofNat 64 (8 * (saved ++ [XRegOrSp.reg .X30]).length)) (8 * ns) ⋆
      region (get s .SP + BitVec.ofNat 64 (8 * (ns + saved.length)) + 8#64)
        (armFrameSize (ns + saved.length) - 8 * (ns + saved.length) - 8) ⋆ G) s.dmem) :
    _root_.Program.wp (emitClean (match saved ++ [XRegOrSp.reg .X30] with
      | [.reg r1] => [armLdpPostSpI r1 .X16 (armFrameSize (ns + saved.length))]
      | .reg r1 :: .reg r2 :: rest =>
          armRestoreRegsIns 2 rest ++ [armLdpPostSpI r1 r2 (armFrameSize (ns + saved.length))]
      | _ => fb))
      (LeavePost (armFrameSize (ns + saved.length)) (saved ++ [XRegOrSp.reg .X30]) s₀' s)
      (fun _ _ => False) s := by
  let tot := ns + saved.length; let sz := armFrameSize tot
  have hregs_ok := armCsRegs_ok hsub
  rcases armRegs_cases hsub with ⟨rfl, hregs⟩ | ⟨r1, r2, rest, hregs⟩
  · have hm0 : (cell64 (get s .SP) (get s₀' (.reg .X30)) ⋆ (region (get s .SP + 8#64) (8 * ns) ⋆
        region (get s .SP + BitVec.ofNat 64 (8 * ns) + 8#64)
          (armFrameSize ns - 8 * ns - 8) ⋆ G)) s.dmem := by
      simp only [List.nil_append, List.length_nil, Nat.add_zero, List.length_singleton,
        Nat.mul_one, List.map_cons, List.map_nil, array64_cons, array64_nil, sep_emp] at hm
      fperm hm
    rw [armFrame_tail_pad_split (get s .SP) ns (by simpa using hF)] at hm0
    obtain ⟨vpad, hvpad⟩ := region_sep_cell64
      (show (region (get s .SP + 8#64) 8 ⋆ (cell64 (get s .SP) (get s₀' (.reg .X30)) ⋆
        (region (get s .SP + 16#64) (armFrameSize ns - 16) ⋆ G))) s.dmem by fperm hm0)
    simp only [emitClean, List.map_cons, List.map_nil, List.nil_append, List.length_nil,
      Nat.add_zero]
    refine armWp_mono (armLdpPostSp_wp .X30 .X16 (armFrameSize ns) (get s₀' (.reg .X30)) vpad
      (R := region (get s .SP + 16#64) (armFrameSize ns - 16) ⋆ G) s (by decide) hsp
      (by fperm hvpad)) ?_
    rintro s' ⟨hsp', hx30, _, hx', hst', hd'⟩
    refine ⟨hsp', fun r hr => ?_, fun x hnr h16 _ => ?_, hst', hd'⟩
    · rw [List.mem_singleton] at hr; subst hr; simp [get_reg, hx30]
    · simp [get_reg, hx' x (fun e => hnr (by simp [e])) h16]
  · have hnd' := hregs ▸ hnd
    have hok_rest : ∀ r ∈ rest, r ≠ .SP ∧ r ∉ armScratch := fun r hr =>
      hregs_ok r (hregs ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    rw [show saved ++ [XRegOrSp.reg .X30] = .reg r1 :: .reg r2 :: rest from hregs] at hm ⊢
    rw [show (XRegOrSp.reg r1 :: XRegOrSp.reg r2 :: rest).length = rest.length + 2 from rfl] at hm
    simp only [List.map_cons, array64_cons] at hm
    rw [show get s .SP + (8 : BitVec 64) = get s .SP + 8#64 by wnf_omega,
      show get s .SP + 8#64 + 8 = get s .SP + 16#64 by wnf_omega] at hm
    refine armWp_mono (armLeave_ldpPost2_wp r1 r2 rest sz (get s₀' (.reg r1)) (get s₀' (.reg r2))
      (Rest := region (get s .SP + BitVec.ofNat 64 (8 * (rest.length + 2))) (8 * ns) ⋆
        region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
      s₀' s (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2 hok_rest
      (fun e => (List.nodup_cons.mp hnd').1 (by simp [e]))
      (fun hm => (List.nodup_cons.mp hnd').1 (List.mem_cons_of_mem _ hm))
      (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 hsp
      (by dsimp only [sz, tot] at hm ⊢; fperm hm)) ?_
    rintro s' ⟨hsp', hr1e, hr2e, hrest, hx', hst', hd'⟩
    refine ⟨hsp', fun r hr => ?_, fun x hnr h16 h17 => ?_, hst', hd'⟩
    · exact (List.mem_cons.mp hr).elim (· ▸ hr1e)
        fun h => (List.mem_cons.mp h).elim (· ▸ hr2e) (hrest _)
    · simp only [List.mem_cons, not_or] at hnr
      exact hx' x hnr.2.2 (fun e => hnr.1 (by simp [e]))
        (fun e => hnr.2.1 (by simp [e])) h16 h17

private theorem armLeaveFn_spec {h : Host} {k nslots : Nat} {saved : List Reg}
    {s₀ s : MachineData} {ra : Int64} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved)
    (hsp : armFramePreds.spOk (get s .SP))
    (hF : armFrameSize (nslots + saved.length) ≤ 2 ^ 64)
    (hm : s.dmem =⋆ region (get s .SP) (8 * nslots) ⋆ armFramePreds.CsFrame
      (get s .SP + BitVec.ofNat 64 (armFrameSize (nslots + saved.length)))
      ra nslots (saved.map (get s₀)) ⋆ G) :
    armMach.FallsTo armCondReads h k (armLeaveFn nslots saved).1
      (saved ++ (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch)) []
      (armLeaveFn nslots saved).2 s
      (fun s' => get s' .SP =
          get s .SP + BitVec.ofNat 64 (armFrameSize (nslots + saved.length)) ∧
        armFramePreds.raReg s' ra ∧ (∀ r ∈ saved, get s' r = get s₀ r) ∧
        (s'.dmem =⋆ armFramePreds.RetAddr (get s .SP + BitVec.ofNat 64
          (armFrameSize (nslots + saved.length))) ra ⋆ region (get s .SP) (armFrameSize
            (nslots + saved.length)) ⋆ G)) post := by
  letI := h
  let tot := nslots + saved.length; let sz := armFrameSize tot
  let regs := saved ++ [XRegOrSp.reg .X30]; let s₀' := wr s₀ .X30 ra.toBitVec
  have hge := armFrameSize_ge tot; obtain ⟨htot8, hsum⟩ := armFrame_bounds nslots saved hF
  obtain ⟨hcs_ne30, hregs_nd, hregs_ok⟩ := armCsRegs_info hnd hsub
  have hm_all : (region (get s .SP) (8 * nslots) ⋆
      array64 (get s .SP + BitVec.ofNat 64 (8 * nslots)) (regs.map (get s₀')) ⋆
      region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G) s.dmem := by
    dsimp only [armFramePreds] at hm; rw [List.length_map, BitVec.add_sub_cancel] at hm
    rw [armFrame_map_ra saved s₀ ra hcs_ne30, array64_append]
    simp only [List.length_map, array64_cons, array64_nil, sep_emp,
      show get s .SP + BitVec.ofNat 64 (8 * nslots) + BitVec.ofNat 64 (8 * saved.length) =
        get s .SP + BitVec.ofNat 64 (8 * tot) by
        dsimp only [tot]; rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]]
    dsimp only [regs, tot, sz] at hm ⊢; fperm hm
  have hmem_back := armLeave_back_mem ra G (regs.map (get s₀')) hge hF
    (by rw [List.length_map]; exact Nat.le_trans (Nat.le_add_left _ (8 * nslots)) (hsum ▸ htot8))
    (by rw [List.length_map, sep_comm]; exact (armFrame_split_2 (get s .SP) hsum htot8).symm)
    (by fperm hm_all)
  apply armFallsTo_of_wp; dsimp only [armLeaveFn, armLeaveFnIns]; split
  · next hc1 =>
    have hns0 : nslots = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hc1; exact hc1.1
    subst hns0
    exact armWp_mono (armLeaveMatch_wp 0 saved (G := G) s₀' s hregs_nd hsub hsp hF (by
      dsimp only [sz, tot, regs] at hm_all ⊢
      simp only [Nat.mul_zero, region_zero, emp_sep, BitVec.add_zero] at hm_all ⊢
      fperm hm_all)) (fun s' hs' => armLeave_fin hcs_ne30 hmem_back hs')
  · split
    · next hc2 =>
      have hns1 : nslots = 1 := by simp only [Bool.and_eq_true, beq_iff_eq] at hc2; exact hc2.1.1
      subst hns1
      rcases armRegs_cons hsub with ⟨r1, rest, hregs⟩; rw [hregs]
      have hok_rest : ∀ r ∈ rest, r ≠ .SP ∧ r ∉ armScratch := fun r hr =>
        hregs_ok r (hregs ▸ List.mem_cons_of_mem _ hr)
      dsimp only [sz, tot, regs] at hm_all ⊢; rw [hregs] at hm_all
      simp only [Nat.mul_one, List.map_cons, array64_cons,
        show get s .SP + 8#64 + 8 = get s .SP + 16#64 by wnf_omega] at hm_all
      obtain ⟨v0, hv0⟩ := region_sep_cell64 (show (region (get s .SP) 8 ⋆
          (cell64 (get s .SP + 8#64) (get s₀' (.reg r1)) ⋆
            (array64 (get s .SP + 16#64) (rest.map (get s₀')) ⋆
              (region (get s .SP + BitVec.ofNat 64 (8 * (1 + saved.length)) + 8#64)
                (armFrameSize (1 + saved.length) - 8 * (1 + saved.length) - 8) ⋆ G))))
          s.dmem by fperm hm_all)
      refine armWp_mono (armLeave_ldpPost2_wp .X16 r1 rest (armFrameSize (1 + saved.length)) v0
        (get s₀' (.reg r1)) (Rest := region (get s .SP + BitVec.ofNat 64 (8 * (1 + saved.length))
          + 8#64) (armFrameSize (1 + saved.length) - 8 * (1 + saved.length) - 8) ⋆ G) s₀' s
        (List.nodup_cons.mp (hregs ▸ hregs_nd)).2 hok_rest (fun e => (hregs_ok (.reg r1)
          (hregs ▸ List.mem_cons_self)).2 (by rw [← e]; simp [armScratch])) (fun hm =>
          (hok_rest (.reg .X16) hm).2 (by simp [armScratch]))
        (List.nodup_cons.mp (hregs ▸ hregs_nd)).1 hsp hv0) ?_
      rintro s' ⟨hsp', _, hr1e, hrest, hx', hst', hd'⟩
      refine armLeave_fin hcs_ne30 hmem_back ⟨hsp', fun r hr => ?_, fun x hnr h16 h17 => ?_,
        hst', hd'⟩
      · rw [hregs] at hr; exact (List.mem_cons.mp hr).elim (· ▸ hr1e) (hrest _)
      · rw [hregs] at hnr; simp only [List.mem_cons, not_or] at hnr
        exact hx' x hnr.2 h16 (fun e => hnr.1 (by simp [e])) h16 h17
    · exact armWp_mono (armLeave_add_wp nslots sz regs s₀' s hregs_nd hregs_ok hsp
        (Rest := region (get s .SP) (8 * nslots) ⋆
          region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
        (by fperm hm_all)) (fun _ => armLeave_fin hcs_ne30 hmem_back)

public theorem armSlotStAt_spec {h : Host} {k savedLen i : Nat} {r : Reg} {s : MachineData}
    {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hr : r ∉ armScratch) (hsp : (get s .SP).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      region (get s .SP + BitVec.ofNat 64 (8 * (armFusedSlotBase savedLen + i))) 8 ⋆ G) :
    armMach.FallsTo armCondReads h k (armSlotStAt savedLen i r) armScratch [] maskNone s
      (fun s' => s'.dmem =⋆
        cell64 (get s .SP + BitVec.ofNat 64 (8 * (armFusedSlotBase savedLen + i))) (get s r) ⋆ G)
      post := armSlotSt_spec hr hsp hmem

public theorem armSlotLdAt_spec {h : Host} {k savedLen i : Nat} {rd : Reg} {v : BitVec 64}
    {s : MachineData} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hrd : rd ∉ armScratch) (hsp : (get s .SP).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      cell64 (get s .SP + BitVec.ofNat 64 (8 * (armFusedSlotBase savedLen + i))) v ⋆ G) :
    armMach.FallsTo armCondReads h k (armSlotLdAt savedLen rd i) (rd :: armScratch) [] maskNone s
      (fun s' => get s' rd = v ∧ s'.dmem = s.dmem) post := armSlotLd_spec hrd hsp hmem

public theorem armEnterFnFused_spec {h : Host} {k nslots : Nat} {saved : List Reg}
    {s : MachineData} {ra : Int64} {G : Mem 64 → Prop} {post : MachineState → Prop}
    (hra : armFramePreds.raReg s ra) (hsp : armFramePreds.spEntry (get s .SP))
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved)
    (hF : armFrameSize (nslots + saved.length) ≤ 2 ^ 64)
    (hm : s.dmem =⋆ armFramePreds.RetAddr (get s .SP) ra ⋆
      region (get s .SP - BitVec.ofNat 64 (armFrameSize (nslots + saved.length)))
        (armFrameSize (nslots + saved.length)) ⋆ G) :
    armMach.FallsTo armCondReads h k (armEnterFnFused nslots saved).1
      (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) [] (armEnterFnFused nslots saved).2 s
      (fun s' => get s' .SP = get s .SP - BitVec.ofNat 64 (armFrameSize (nslots + saved.length)) ∧
        (s'.dmem =⋆ region (get s' .SP + BitVec.ofNat 64 (8 * armFusedSlotBase saved.length))
          (8 * nslots) ⋆ armCsFrameFused (get s .SP) ra nslots (saved.map (get s)) ⋆ G)) post := by
  letI := h
  let tot := nslots + saved.length; let sz := armFrameSize tot
  let sp' := get s .SP - BitVec.ofNat 64 sz; let regs := saved ++ [XRegOrSp.reg .X30]
  have hge := armFrameSize_ge tot; have hsp'_al := aligned16_sub hsp (armFrameSize_mod tot)
  have hregs_len : regs.length = armFusedSlotBase saved.length := by simp [regs, armFusedSlotBase]
  have hregs_ok := armCsRegs_ok hsub; obtain ⟨htot8, hsum⟩ := armFrame_bounds nslots saved hF
  have hsum' : 8 * regs.length + 8 * nslots = 8 * tot + 8 := (Nat.add_comm _ _).trans hsum
  have hreg_all : s.dmem =⋆ region sp' (8 * regs.length) ⋆
      region (sp' + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
      region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G := by
    dsimp only [armFramePreds] at hm
    rw [region_zero, emp_sep, armFrame_split_pad sp' hge hF, armFrame_split_2 sp' hsum' htot8] at hm
    dsimp only [sp', sz, tot] at hm ⊢; fperm hm
  have hfin : ∀ s' Rest, EnterPost sz sp' regs Rest s s' →
      (Rest = region (sp' + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
        region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G) →
      (get s' .SP = sp' ∧ (s'.dmem =⋆
        region (get s' .SP + BitVec.ofNat 64 (8 * armFusedSlotBase saved.length)) (8 * nslots) ⋆
        armCsFrameFused (get s .SP) ra nslots (saved.map (get s)) ⋆ G)) ∧
      armMach.Frame armCondReads s s' (armFrame.sp :: armFrame.raRegs ++ armFrame.scratch) []
        maskNone := by
    rintro s' Rest h' rfl
    obtain ⟨hspEq, hd', hfr⟩ := armEnter_fin_core hra h'
    rw [hregs_len] at hd'
    refine ⟨⟨hspEq, ?_⟩, hfr⟩
    rw [hspEq]; dsimp only [armCsFrameFused, sp', sz, tot] at hd' hspEq ⊢; rw [List.length_map]
    fperm hd'
  apply armFallsTo_of_wp; dsimp only [armEnterFnFused, armEnterFnFusedIns]; split
  · exact armWp_mono (armEnterMatch_wp nslots saved (G := G) s hsub hsp hF
      (by dsimp only [sp', sz, tot, regs] at hreg_all ⊢; exact hreg_all))
      (fun s' hs' => hfin s' _ hs' rfl)
  · exact armWp_mono (armEnter_sub_wp 0 sz regs s
      (by rw [Nat.mul_zero, Nat.zero_add]
          exact Nat.le_trans (Nat.le_add_right (8 * regs.length) (8 * nslots)) (hsum' ▸ htot8))
      hregs_ok
      hsp'_al (Rest := region (sp' + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
        region (sp' + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
      (by simp only [Nat.mul_zero, BitVec.add_zero]
          dsimp only [sp', sz, tot] at hreg_all ⊢; fperm hreg_all))
      (fun s' hs' => hfin s' _ (by simp only [Nat.mul_zero, BitVec.add_zero] at hs'; exact hs') rfl)

public theorem armLeaveFnFused_spec {h : Host} {k nslots : Nat} {saved : List Reg}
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
        armFramePreds.raReg s' ra ∧ (∀ r ∈ saved, get s' r = get s₀ r) ∧
        (s'.dmem =⋆ armFramePreds.RetAddr (get s .SP + BitVec.ofNat 64
          (armFrameSize (nslots + saved.length))) ra ⋆ region (get s .SP) (armFrameSize
            (nslots + saved.length)) ⋆ G)) post := by
  letI := h
  let tot := nslots + saved.length; let sz := armFrameSize tot
  let regs := saved ++ [XRegOrSp.reg .X30]; let s₀' := wr s₀ .X30 ra.toBitVec
  have hge := armFrameSize_ge tot; obtain ⟨htot8, hsum⟩ := armFrame_bounds nslots saved hF
  have hregs_len : regs.length = armFusedSlotBase saved.length := by simp [regs, armFusedSlotBase]
  obtain ⟨hcs_ne30, hregs_nd, hregs_ok⟩ := armCsRegs_info hnd hsub
  have hsum' : 8 * regs.length + 8 * nslots = 8 * tot + 8 := (Nat.add_comm _ _).trans hsum
  have hm_all : (array64 (get s .SP) (regs.map (get s₀')) ⋆
      region (get s .SP + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
      region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G) s.dmem := by
    dsimp only [armCsFrameFused] at hm
    rw [List.length_map, BitVec.add_sub_cancel, ← hregs_len] at hm
    rw [armFrame_map_ra saved s₀ ra hcs_ne30, array64_append]
    simp only [List.length_map, array64_cons, array64_nil, sep_emp]
    dsimp only [regs, tot, sz] at hm ⊢; fperm hm
  have hmem_back := armLeave_back_mem ra G (regs.map (get s₀')) hge hF
    (by rw [List.length_map]; exact Nat.le_trans (Nat.le_add_right _ (8 * nslots)) (hsum' ▸ htot8))
    (by rw [List.length_map]; exact (armFrame_split_2 (get s .SP) hsum' htot8).symm)
    (by fperm hm_all)
  apply armFallsTo_of_wp; dsimp only [armLeaveFnFused, armLeaveFnFusedIns]; split
  · exact armWp_mono (armLeaveMatch_wp nslots saved (G := G) s₀' s hregs_nd hsub hsp hF
      (by dsimp only [sz, tot, regs] at hm_all ⊢; fperm hm_all))
      (fun s' hs' => armLeave_fin hcs_ne30 hmem_back hs')
  · exact armWp_mono (armLeave_add_wp 0 sz regs s₀' s hregs_nd hregs_ok hsp
      (Rest := region (get s .SP + BitVec.ofNat 64 (8 * regs.length)) (8 * nslots) ⋆
        region (get s .SP + BitVec.ofNat 64 (8 * tot) + 8#64) (sz - 8 * tot - 8) ⋆ G)
      (by simp only [Nat.mul_zero, BitVec.add_zero]; fperm hm_all))
      (fun _ => armLeave_fin hcs_ne30 hmem_back)

public theorem armFrameSpec_spec : FrameSpec armMach armFrame armCondReads armFramePreds := {
  sp_disj := by simp, scratch_disj := by simp, cs_disj := by simp, ra_disj := by simp,
  argRegs_nodup := by decide, retRegs_nodup := by decide, retAddr_region := fun _ _ _ h => h,
  raReg_of_raRegs := fun _ _ _ h hra => by
    dsimp [armFramePreds] at hra ⊢; rw [← hra]; exact h (.reg .X30) (by simp),
  slots_le_frameSize := armFrameSize_slots,
  spOk_frame := armSpFrame_aligned,
  spEntry_call := fun sp ns h => by
    simpa [BitVec.sub_zero] using armSpFrame_aligned sp ns h,
  labelAddr_eq := fun {h} {_} {_} hk hf => letI := h; Host.label!_eq_addrOf hk hf,
  label_spec := fun {h} {_} {_} {_} {_} hi hrun => letI := h; Host.eventually_label hi hrun,
  prologue_spec := fun hra hsp hF hm => armPrologue_spec hra hsp hF hm,
  epilogue_spec := fun hsp hF hm => armEpilogue_spec hsp hF hm,
  slotSt_spec := fun hr hsp hm => armSlotSt_spec hr hsp hm,
  slotLd_spec := fun hrd hsp hm => armSlotLd_spec hrd hsp hm,
  enterFn_spec := fun hfn hra hsp _ hsub hF hm => by
    cases hfn; exact armEnterFn_spec hra hsp hsub hF hm,
  leaveFn_spec := fun hfn hnd hsub hsp hF hm => by
    cases hfn; exact armLeaveFn_spec hnd hsub hsp hF hm,
  canonAbi_spec := fun ht hr hh => armCanonAbi_spec ht hr hh,
  call_spec := fun hc hm hk => armCall_spec hc hm hk,
  exitJmp_spec := fun hc hk => armExitJmp_spec hc hk,
  ret_spec := fun hc hra _ hk => armRet_spec hc hra hk,
  callIdxReg_disj := fun hr => by cases hr; simp [armScratch],
  callTable_spec := fun hr hc hidx hm hk => armCallTable_spec hr hc hidx hm hk,
  roAddr_spec := fun {fn h k rd sym s post} hfn hns hnsp => by
    cases hfn
    exact armSymAddrReg_spec (h := h) (k := k) (sym := sym) (rd := rd) (s := s) ⟨hnsp, hns⟩,
  spOff_spec := fun hfn _ hsp => by cases hfn; exact armSpOff_spec hsp,
  spFrame_aligned := fun _ => armSpFrame_aligned,
  callIndReg_disj := fun hr => by cases hr; simp [armScratch],
  callInd_spec := fun {fn h k r s G post} hr hfn hc hm hk => by
    cases hr; cases hfn
    exact armCallReg_spec (h := h) (by decide) hc hm hk,
  fnAddr_spec := fun {fn h k rd sym s post} hfn hns hnsp => by
    cases hfn
    exact armSymAddrReg_spec (h := h) (k := k) (sym := sym) (rd := rd) (s := s) ⟨hnsp, hns⟩ }

@[expose] public def armFrameSpec : FrameTarget armMach armFrame armCondReads where
  toFramePreds := armFramePreds; spec := armFrameSpec_spec

public theorem armFrameLargeSpec_spec :
    FrameSpec armMach armFrameLarge armCondReads armFramePreds :=
  { sp_disj := armFrameSpec_spec.sp_disj, scratch_disj := armFrameSpec_spec.scratch_disj,
    cs_disj := armFrameSpec_spec.cs_disj, ra_disj := armFrameSpec_spec.ra_disj,
    argRegs_nodup := armFrameSpec_spec.argRegs_nodup,
    retRegs_nodup := armFrameSpec_spec.retRegs_nodup,
    retAddr_region := armFrameSpec_spec.retAddr_region,
    raReg_of_raRegs := armFrameSpec_spec.raReg_of_raRegs,
    slots_le_frameSize := armFrameSpec_spec.slots_le_frameSize,
    spOk_frame := armFrameSpec_spec.spOk_frame, spEntry_call := armFrameSpec_spec.spEntry_call,
    labelAddr_eq := armFrameSpec_spec.labelAddr_eq, label_spec := armFrameSpec_spec.label_spec,
    prologue_spec := armFrameSpec_spec.prologue_spec,
    epilogue_spec := armFrameSpec_spec.epilogue_spec,
    slotSt_spec := armFrameSpec_spec.slotSt_spec, slotLd_spec := armFrameSpec_spec.slotLd_spec,
    enterFn_spec := armFrameSpec_spec.enterFn_spec, leaveFn_spec := armFrameSpec_spec.leaveFn_spec,
    canonAbi_spec := armFrameSpec_spec.canonAbi_spec, call_spec := armFrameSpec_spec.call_spec,
    exitJmp_spec := armFrameSpec_spec.exitJmp_spec, ret_spec := armFrameSpec_spec.ret_spec,
    callIdxReg_disj := armFrameSpec_spec.callIdxReg_disj,
    callTable_spec := fun hr hc hidx hm hk => armCallTableLarge_spec hr hc hidx hm hk,
    roAddr_spec := armFrameSpec_spec.roAddr_spec, spOff_spec := armFrameSpec_spec.spOff_spec,
    spFrame_aligned := armFrameSpec_spec.spFrame_aligned,
    callIndReg_disj := armFrameSpec_spec.callIndReg_disj,
    callInd_spec := armFrameSpec_spec.callInd_spec, fnAddr_spec := armFrameSpec_spec.fnAddr_spec }

@[expose] public def armFrameLargeSpec : FrameTarget armMach armFrameLarge armCondReads where
  toFramePreds := armFramePreds; spec := armFrameLargeSpec_spec

/-! ## 6. `NoLab` lemmas -/

section NoLab
open Kraken (Directive)
public theorem armPrologue_noLab (ns : Nat) (l : Sym) :
    Directive.label l ∉ (armFrame.prologue ns).1 :=
  emitClean_noLab _ l
public theorem armEpilogue_noLab (ns : Nat) (l : Sym) :
    Directive.label l ∉ (armFrame.epilogue ns).1 :=
  emitClean_noLab _ l
public theorem armSlotSt_noLab (i : Nat) (r : Reg) (l : Sym) :
    Directive.label l ∉ armFrame.slotSt i r :=
  emitClean_noLab _ l
public theorem armSlotLd_noLab (rd : Reg) (i : Nat) (l : Sym) :
    Directive.label l ∉ armFrame.slotLd rd i :=
  emitClean_noLab _ l
private theorem armSaveRegs_noLab (base : Nat) (rs : List Reg) (l : Sym) :
    Directive.label l ∉ armSaveRegs base rs := emitClean_noLab _ l
public theorem armEnterFn_noLab (nslots : Nat) (saved : List Reg) (l : Sym) :
    Directive.label l ∉ (armEnterFn nslots saved).1 := emitClean_noLab _ l
public theorem armLeaveFn_noLab (nslots : Nat) (saved : List Reg) (l : Sym) :
    Directive.label l ∉ (armLeaveFn nslots saved).1 := emitClean_noLab _ l
private theorem armSlotStAt_noLab (savedLen i : Nat) (r : Reg) (l : Sym) :
    Directive.label l ∉ armSlotStAt savedLen i r := emitClean_noLab _ l
private theorem armSlotLdAt_noLab (savedLen : Nat) (rd : Reg) (i : Nat) (l : Sym) :
    Directive.label l ∉ armSlotLdAt savedLen rd i := emitClean_noLab _ l
private theorem armEnterFnFused_noLab (nslots : Nat) (saved : List Reg) (l : Sym) :
    Directive.label l ∉ (armEnterFnFused nslots saved).1 := emitClean_noLab _ l
private theorem armLeaveFnFused_noLab (nslots : Nat) (saved : List Reg) (l : Sym) :
    Directive.label l ∉ (armLeaveFnFused nslots saved).1 := emitClean_noLab _ l
private theorem armRestoreRegs_noLab (base : Nat) (rs : List Reg) (l : Sym) :
    Directive.label l ∉ armRestoreRegs base rs := emitClean_noLab _ l
public theorem armCanonAbi_noLab (t : Ty) (r : Reg) (l : Sym) :
    Directive.label l ∉ (armFrame.canonAbi t r).1 := emitClean_noLab _ l
public theorem armCall_noLab (sym l : Sym) : Directive.label l ∉ armFrame.call sym :=
  emitClean_noLab _ l
public theorem armExitJmp_noLab (sym l : Sym) : Directive.label l ∉ armFrame.exitJmp sym :=
  emitClean_noLab _ l
public theorem armRet_noLab (l : Sym) : Directive.label l ∉ armFrame.ret := emitClean_noLab _ l
public theorem armSymAddrReg_noLab (sym : Sym) (rd : Reg) (l : Sym) :
    Directive.label l ∉ armSymAddrReg sym rd := by
  cases rd with | reg x => exact armSymAddr_noLab x sym l | SP => simp [armSymAddrReg]
public theorem armCallReg_noLab (r : Reg) (l : Sym) : Directive.label l ∉ armCallReg r :=
  emitClean_noLab _ l
private theorem armJmpReg_noLab (r : Reg) (l : Sym) : Directive.label l ∉ armJmpReg r :=
  emitClean_noLab _ l
public theorem armCallTable_noLab (tblName : Sym) (r : Reg) (l : Sym) :
    Directive.label l ∉ armFrame.callTable tblName r := emitClean_noLab _ l
public theorem armCallTableLarge_noLab (tblName : Sym) (r : Reg) (l : Sym) :
    Directive.label l ∉ armFrameLarge.callTable tblName r := emitClean_noLab _ l
public theorem armCallTableLargeSfi_noLab (tblName : Sym) (bound : Nat) (r : Reg) (l : Sym) :
    Directive.label l ∉ armCallTableLargeSfi tblName bound r := emitClean_noLab _ l
public theorem armSpOff_noLab (rd : Reg) (off : Nat) (l : Sym) :
    Directive.label l ∉ armSpOff rd off := emitClean_noLab _ l
end NoLab

/-! ## 6b. `PureB` & `NonPair` lemmas -/

private theorem armSubSpIns_pure (n : Nat) : PureIns 2 (armSubSpIns n) := by
  dsimp [armSubSpIns]; pure_ins
private theorem armAddSpIns_pure (n : Nat) : PureIns 2 (armAddSpIns n) := by
  dsimp [armAddSpIns]; pure_ins
private theorem armStSpXRegIns_pure (r : XReg) (o : Nat) : PureIns 2 (armStSpXRegIns r o) := by
  dsimp [armStSpXRegIns]; pure_ins
private theorem armLdSpXRegIns_pure (r : XReg) (o : Nat) : PureIns 2 (armLdSpXRegIns r o) := by
  dsimp [armLdSpXRegIns]; pure_ins

macro_rules | `(tactic| pure_ins_raw) => `(tactic| (
  first | exact armSubSpIns_pure _ | exact armAddSpIns_pure _
        | exact armStSpXRegIns_pure _ _ | exact armLdSpXRegIns_pure _ _))

public theorem armPrologue_pureB (ns : Nat) : PureB (armFrame.prologue ns).1 := by
  refine PureIns.emitClean (n := 4) ?_; dsimp [armFrame, armPrologue, armPrologueIns]; pure_ins
public theorem armEpilogue_pureB (ns : Nat) : PureB (armFrame.epilogue ns).1 := by
  refine PureIns.emitClean (n := 4) ?_; dsimp [armFrame, armEpilogue, armEpilogueIns]; pure_ins
private theorem armSlotStIns_pure (i : Nat) (r : Reg) : PureIns 3 (armSlotStIns i r) := by
  cases r <;> dsimp [armSlotStIns] <;> pure_ins
private theorem armSlotLdIns_pure (r : Reg) (i : Nat) : PureIns 3 (armSlotLdIns r i) := by
  cases r <;> dsimp [armSlotLdIns] <;> pure_ins
public theorem armSlotSt_pureB (i : Nat) (r : Reg) : PureB (armFrame.slotSt i r) :=
  (armSlotStIns_pure i r).emitClean
public theorem armSlotLd_pureB (rd : Reg) (i : Nat) : PureB (armFrame.slotLd rd i) :=
  (armSlotLdIns_pure rd i).emitClean
private theorem armSpOffIns_pure (rd : Reg) (off : Nat) : PureIns 2 (armSpOffIns rd off) := by
  cases rd <;> dsimp only [armSpOffIns] <;> pure_ins
public theorem armSpOff_pureB (rd : Reg) (off : Nat) : PureB (armSpOff rd off) :=
  (armSpOffIns_pure rd off).emitClean

public theorem armCanonAbi_pureB (t : Ty) (r : Reg) : PureB (armFrame.canonAbi t r).1 := by
  have hx : ∀ x, PureIns 1 (armCanonAbiXRegIns t x) := fun x => by
    cases t <;> (try dsimp [armCanonAbiXRegIns]) <;> pure_ins
  refine PureIns.emitClean (n := 3) ?_
  cases r with | reg x => exact (hx x).mono (by decide) | SP =>
    have hx16 := hx .X16; cases t <;> (try dsimp [armCanonAbiIns]) <;> pure_ins

private theorem armSaveRegsIns_pure :
    ∀ (rs : List Reg) (i : Nat), PureIns (3 * rs.length) (armSaveRegsIns i rs)
  | [], _ => PureIns.nil
  | [r], i => PureIns.of_bound (armSlotStIns_pure i r) (by simp)
  | .reg r1 :: .reg r2 :: rs, i => by
    have hp : PureIns 4 (armStpSpXRegIns r1 r2 (8 * i)) := by
      dsimp only [armStpSpXRegIns]; split
      · exact (PureIns.single rfl).pad 4
      · exact (armStSpXRegIns_pure r1 (8 * i)).append (armStSpXRegIns_pure r2 (8 * i + 8))
    exact PureIns.of_bound (hp.append (armSaveRegsIns_pure rs (i + 2)))
      (by simp only [List.length_cons, Nat.mul_succ]; rw [Nat.add_comm 4, Nat.add_assoc]
          exact Nat.add_le_add_left (by decide) _)
  | .SP :: r2 :: rs, i => by
    cases r2 <;> exact PureIns.of_bound
      ((armSlotStIns_pure i .SP).append (armSaveRegsIns_pure (_ :: rs) (i + 1)))
      (by simp only [List.length_cons, Nat.mul_succ]; rw [Nat.add_comm 3]; exact Nat.le_refl _)
  | .reg r1 :: .SP :: rs, i => PureIns.of_bound
    ((armSlotStIns_pure i (.reg r1)).append (armSaveRegsIns_pure (.SP :: rs) (i + 1)))
    (by simp only [List.length_cons, Nat.mul_succ]; rw [Nat.add_comm 3]; exact Nat.le_refl _)
termination_by rs _ => rs.length

private theorem armRestoreRegsIns_pure :
    ∀ (rs : List Reg) (i : Nat), PureIns (3 * rs.length) (armRestoreRegsIns i rs)
  | [], _ => PureIns.nil
  | [r], i => PureIns.of_bound (armSlotLdIns_pure r i) (by simp)
  | .reg r1 :: .reg r2 :: rs, i => by
    have hp : PureIns 4 (armLdpSpXRegIns r1 r2 (8 * i)) := by
      dsimp only [armLdpSpXRegIns]; split
      · exact (PureIns.single rfl).pad 4
      · exact (armLdSpXRegIns_pure r1 (8 * i)).append (armLdSpXRegIns_pure r2 (8 * i + 8))
    exact PureIns.of_bound (hp.append (armRestoreRegsIns_pure rs (i + 2)))
      (by simp only [List.length_cons, Nat.mul_succ]; rw [Nat.add_comm 4, Nat.add_assoc]
          exact Nat.add_le_add_left (by decide) _)
  | .SP :: r2 :: rs, i => by
    cases r2 <;> exact PureIns.of_bound
      ((armSlotLdIns_pure .SP i).append (armRestoreRegsIns_pure (_ :: rs) (i + 1)))
      (by simp only [List.length_cons, Nat.mul_succ]; rw [Nat.add_comm 3]; exact Nat.le_refl _)
  | .reg r1 :: .SP :: rs, i => PureIns.of_bound
    ((armSlotLdIns_pure (.reg r1) i).append (armRestoreRegsIns_pure (.SP :: rs) (i + 1)))
    (by simp only [List.length_cons, Nat.mul_succ]; rw [Nat.add_comm 3]; exact Nat.le_refl _)
termination_by rs _ => rs.length

private theorem armSaveRegs_pureB {i : Nat} {rs : List Reg} (h : 8 * i + 8 * rs.length ≤ 2 ^ 64) :
    PureB (armSaveRegs i rs) := by
  have h8 : 8 * rs.length ≤ 8 * 2 ^ 61 := Nat.le_trans (Nat.le_add_left _ (8 * i)) h
  have hle : rs.length ≤ 2 ^ 61 := Nat.le_of_mul_le_mul_left h8 (by decide)
  exact (armSaveRegsIns_pure rs i).emitClean
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 hle) (by decide))

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] (xs ys : List α)
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with | nil => simp | cons x _ ih =>
    rw [List.nodup_cons] at hnd; have hmem := hsub x List.mem_cons_self
    have hlen : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hmem]
      exact Nat.sub_add_cancel (List.length_pos_iff.mpr (List.ne_nil_of_mem hmem))
    have hih := ih (ys.erase x) hnd.2 fun z hz => (List.mem_erase_of_ne
      (fun e => hnd.1 (by subst e; exact hz))).mpr (hsub z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons, ← hlen]
    exact Nat.succ_le_succ hih

private theorem arm_saved_len_le {saved : List Reg} (hnd : saved.Nodup)
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) : saved.length ≤ 11 :=
  nodup_subset_length_le saved armFrame.calleeSaved hnd hsub

private theorem armRestoreRegs_pureB {i : Nat} {rs : List Reg} (hnd : rs.Nodup)
    (hsub : ∀ r ∈ rs, r ∈ armFrame.calleeSaved) : PureB (armRestoreRegs i rs) :=
  (armRestoreRegsIns_pure rs i).emitClean
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 3 (arm_saved_len_le hnd hsub)) (by decide))

private theorem armSubSave_pure (nslots idx : Nat) (saved : List Reg) (hnd : saved.Nodup)
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) : PureIns 38 (armSubSpIns (armFrameSize
      (nslots + saved.length)) ++ armSaveRegsIns idx (saved ++ [XRegOrSp.reg .X30])) :=
  ((armSubSpIns_pure _).append (armSaveRegsIns_pure _ _)).pad 38
    (by simp only [List.length_append, List.length_singleton]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3
          (Nat.succ_le_succ (arm_saved_len_le hnd hsub))) 2) (by decide))

private theorem armRestoreAdd_pure (nslots idx : Nat) (saved : List Reg) (hnd : saved.Nodup)
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) : PureIns 38 (armRestoreRegsIns idx
      (saved ++ [XRegOrSp.reg .X30]) ++ armAddSpIns (armFrameSize (nslots + saved.length))) :=
  ((armRestoreRegsIns_pure _ _).append (armAddSpIns_pure _)).pad 38
    (by simp only [List.length_append, List.length_singleton]
        exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3
          (Nat.succ_le_succ (arm_saved_len_le hnd hsub))) 2) (by decide))

private theorem armEnterMatch_pure (sz : Nat) (saved : List Reg) (fb : List Instr)
    (_hfb : PureIns 38 fb) (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    PureIns 38 (match saved ++ [XRegOrSp.reg .X30] with
      | [.reg r1] => [armStpPreSpI (.reg r1) .XZR sz]
      | .reg r1 :: .reg r2 :: rest => armStpPreSpI (.reg r1) (.reg r2) sz :: armSaveRegsIns 2 rest
      | _ => fb) := by
  have hle := arm_saved_len_le hnd hsub; rcases armRegs_cases hsub with ⟨rfl, _⟩ | ⟨r1, r2, rest, h⟩
  · exact (PureIns.single rfl).pad 38
  · rw [h]
    have hrl : rest.length ≤ 10 := by
      have hl := congrArg List.length h
      simp only [List.length_append, List.length_cons] at hl
      have hl' := Nat.succ.inj hl
      rw [hl'] at hle; exact Nat.le_of_succ_le_succ hle
    exact (PureIns.cons rfl (armSaveRegsIns_pure rest 2)).pad 38
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hrl) 1) (by decide))

private theorem armLeaveMatch_pure (sz : Nat) (saved : List Reg) (fb : List Instr)
    (_hfb : PureIns 38 fb) (hnd : saved.Nodup) (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) :
    PureIns 38 (match saved ++ [XRegOrSp.reg .X30] with
      | [.reg r1] => [armLdpPostSpI r1 .X16 sz]
      | .reg r1 :: .reg r2 :: rest => armRestoreRegsIns 2 rest ++ [armLdpPostSpI r1 r2 sz]
      | _ => fb) := by
  have hle := arm_saved_len_le hnd hsub; rcases armRegs_cases hsub with ⟨rfl, _⟩ | ⟨r1, r2, rest, h⟩
  · exact (PureIns.single rfl).pad 38
  · rw [h]
    have hrl : rest.length ≤ 10 := by
      have hl := congrArg List.length h
      simp only [List.length_append, List.length_cons] at hl
      have hl' := Nat.succ.inj hl
      rw [hl'] at hle; exact Nat.le_of_succ_le_succ hle
    exact ((armRestoreRegsIns_pure rest 2).append (PureIns.single rfl)).pad 38
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hrl) 1) (by decide))

public theorem armEnterFn_pureB {nslots : Nat} {saved : List Reg} (hnd : saved.Nodup)
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) : PureB (armEnterFn nslots saved).1 := by
  refine PureIns.emitClean (n := 38) ?_; dsimp [armEnterFn, armEnterFnIns]
  split
  · exact armEnterMatch_pure _ saved _ (armSubSave_pure nslots nslots saved hnd hsub) hnd hsub
  · split
    · rcases armRegs_cons hsub with ⟨r1, rest, h⟩; rw [h]
      have hrl : rest.length ≤ 11 := by
        have hl := congrArg List.length h
        simp only [List.length_append, List.length_cons] at hl
        exact Nat.succ.inj hl.symm ▸ arm_saved_len_le hnd hsub
      exact (PureIns.cons rfl (armSaveRegsIns_pure rest 2)).pad 38
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hrl) 1) (by decide))
    · exact armSubSave_pure nslots nslots saved hnd hsub

public theorem armLeaveFn_pureB {nslots : Nat} {saved : List Reg} (hnd : saved.Nodup)
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) : PureB (armLeaveFn nslots saved).1 := by
  refine PureIns.emitClean (n := 38) ?_; dsimp [armLeaveFn, armLeaveFnIns]
  split
  · exact armLeaveMatch_pure _ saved _ (armRestoreAdd_pure nslots nslots saved hnd hsub) hnd hsub
  · split
    · rcases armRegs_cons hsub with ⟨r1, rest, h⟩; rw [h]
      have hrl : rest.length ≤ 11 := by
        have hl := congrArg List.length h
        simp only [List.length_append, List.length_cons] at hl
        exact Nat.succ.inj hl.symm ▸ arm_saved_len_le hnd hsub
      exact ((armRestoreRegsIns_pure rest 2).append (PureIns.single rfl)).pad 38
        (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hrl) 1) (by decide))
    · exact armRestoreAdd_pure nslots nslots saved hnd hsub

private theorem armSlotStAt_pureB (savedLen i : Nat) (r : Reg) : PureB (armSlotStAt savedLen i r) :=
  (armSlotStIns_pure (armFusedSlotBase savedLen + i) r).emitClean
private theorem armSlotLdAt_pureB (savedLen : Nat) (rd : Reg) (i : Nat) :
    PureB (armSlotLdAt savedLen rd i) :=
  (armSlotLdIns_pure rd (armFusedSlotBase savedLen + i)).emitClean

public theorem armEnterFnFused_pureB {nslots : Nat} {saved : List Reg} (hnd : saved.Nodup)
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) : PureB (armEnterFnFused nslots saved).1 := by
  refine PureIns.emitClean (n := 38) ?_; dsimp [armEnterFnFused, armEnterFnFusedIns]
  split
  · exact armEnterMatch_pure _ saved _ (armSubSave_pure nslots 0 saved hnd hsub) hnd hsub
  · exact armSubSave_pure nslots 0 saved hnd hsub

public theorem armLeaveFnFused_pureB {nslots : Nat} {saved : List Reg} (hnd : saved.Nodup)
    (hsub : ∀ r ∈ saved, r ∈ armFrame.calleeSaved) : PureB (armLeaveFnFused nslots saved).1 := by
  refine PureIns.emitClean (n := 38) ?_; dsimp [armLeaveFnFused, armLeaveFnFusedIns]
  split
  · exact armLeaveMatch_pure _ saved _ (armRestoreAdd_pure nslots 0 saved hnd hsub) hnd hsub
  · exact armRestoreAdd_pure nslots 0 saved hnd hsub

public theorem armCall_nonpair (sym : Sym) : NonPair (armFrame.call sym) :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl, fun _ => rfl⟩
public theorem armExitJmp_nonpair (sym : Sym) : NonPair (armFrame.exitJmp sym) :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl, fun _ => rfl⟩
public theorem armRet_nonpair : NonPair armFrame.ret :=
  ⟨by simp [emitClean], fun _ h => by simp [emitClean] at h; subst h; rfl, fun _ => rfl⟩
public theorem armCallTable_nonpair (tblName : Sym) {r : Reg}
    (hr : armFrame.callIdxReg? = some r) : NonPair (armFrame.callTable tblName r) := by
  cases hr
  exact NonPair.of_emitClean (by simp [armCallTableIns])
    (fun i hi => by
      simp only [armCallTableIns, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl) rfl

public theorem armCallTableLarge_nonpair (tblName : Sym) {r : Reg}
    (hr : armFrameLarge.callIdxReg? = some r) : NonPair (armFrameLarge.callTable tblName r) := by
  cases hr
  exact NonPair.of_emitClean (by simp [armCallTableLargeIns])
    (fun i hi => by
      simp only [armCallTableLargeIns, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> rfl) rfl

public theorem armCallTableLargeSfi_nonpair (tblName : Sym) (bound : Nat) {r : Reg}
    (hr : r ≠ .SP) : NonPair (armCallTableLargeSfi tblName bound r) := by
  cases r with
  | SP => exact absurd rfl hr
  | reg x =>
    exact NonPair.of_emitClean (by simp [armCallTableLargeSfiIns])
      (fun i hi => by
        simp only [armCallTableLargeSfiIns, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) rfl

public theorem armSymAddrReg_nonpair (sym : Sym) (rd : Reg) (hnsp : rd ≠ armFrame.sp) :
    NonPair (armSymAddrReg sym rd) := by
  cases rd with | SP => exact absurd rfl hnsp | reg x =>
    exact ⟨by simp [armSymAddrReg, armSymAddr], fun d hd => by
      simp only [armSymAddrReg, armSymAddr, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> rfl, fun _ => rfl⟩

public theorem armCallReg_nonpair {r : Reg} (hr : r ≠ .SP) : NonPair (armCallReg r) := by
  cases r with
  | SP => exact absurd rfl hr
  | reg x =>
    exact NonPair.of_emitClean (by simp [armCallRegIns])
      (fun i hi => by
        simp only [armCallRegIns, List.mem_cons, List.not_mem_nil, or_false] at hi
        subst hi; rfl) rfl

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
example : ⸨prog| adr x16, tbl ⸩ = [armAdr .X16 "tbl"] := rfl
example : ⸨prog| adr x16, tbl
  add x16, x16, x9, lsl #2
  blr x16 ⸩ = armFrame.callTable "tbl" (.reg .X9) := rfl
example : ⸨prog| adrp x16, tbl
  add x16, x16, :lo12:tbl
  add x16, x16, x9, lsl #2
  blr x16 ⸩ = armFrameLarge.callTable "tbl" (.reg .X9) := rfl
example : ⸨prog| cmp x9, #2
  csel x17, x9, xzr, lo
  adrp x16, tbl
  add x16, x16, :lo12:tbl
  add x16, x16, x17, lsl #2
  blr x16 ⸩ = armCallTableLargeSfi "tbl" 2 (.reg .X9) := rfl
example : ⸨prog| tbl:
  b f0
  b f1 ⸩ = armFrame.emitTable ⟨"tbl", ["f0", "f1"]⟩ := rfl
example : ⸨prog| add x0, sp, #16 ⸩ = armSpOff (.reg .X0) 16 := rfl
example : ⸨prog| ldr x16, =4096
  add x0, sp, x16 ⸩ = armSpOff (.reg .X0) 4096 := rfl
end ParserChecks

end LeanQbe.T.Arm64
