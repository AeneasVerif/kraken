module

public import LeanQbe.T.Arm64.IselLemmas1

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 2a

Weakest-precondition correctness invariants for core scalar `armOp` builders: `armBoolOp`,
`armCopyBits`, `armZextOp`, `armSextOp`, `armTruncOp`, `armOfBoolOp`, `armBinOp`, `neg`,
`not`, `armShiftOp`, and `armRotOp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-! ## 1. Operand-pair combinators & shared helpers -/

theorem not_not_eq_true {b : Bool} (h : ¬ ((!b) = true)) : b = true := by
  cases b <;> simp at h ⊢

theorem option_none_or_some {α : Type} (o : Option α) : o = none ∨ ∃ a, o = some a := by
  cases o <;> simp

theorem setWidth8_and (a b : BitVec 32) : (a &&& b).setWidth 8 = a.setWidth 8 &&& b.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 32 by omega]
private theorem setWidth8_or (a b : BitVec 32) :
    (a ||| b).setWidth 8 = a.setWidth 8 ||| b.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 32 by omega]
theorem setWidth8_xor (a b : BitVec 32) : (a ^^^ b).setWidth 8 = a.setWidth 8 ^^^ b.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 32 by omega]

@[t_step_simp] theorem getRegOrSp_low_reg (regs : Reg64s) (r : XReg) (w : RegWidth) :
    regs.getRegOrSp (.low (.reg r) w) = (regs.getXReg r).toBitVec.setWidth w.bits := by
  cases w <;> simp [Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, BitVec.take] <;> rfl

@[t_step_simp] theorem setRegOrSp_low_reg (regs : Reg64s) (r : XReg) (w : RegWidth)
  (v : BitVec w.bits) :
    regs.setRegOrSp (.low (.reg r) w) v = regs.setXReg r (v.setWidth 64) := by
  cases w <;> rfl

theorem mem_armWidths {n : Nat} (hn : n ∈ [8, 16, 32, 64]) :
    n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 := by simpa using hn

theorem mem_armWidths_le_64 {n : Nat} (hn : n ∈ [8, 16, 32, 64]) : n ≤ 64 := by
  rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> decide

theorem mem_armWidths_le_armWidth {n : Nat} (hn : n ∈ [8, 16, 32, 64]) :
    n ≤ (armWidthOf n).bits := by
  rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> decide

theorem trel1_inv {R : ∀ t, PArg Reg Empty ArmCond t → Val t → Prop} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {v : Val t} (h : TRel R (as := [t]) (pa, ()) (v, ())) :
    R t pa v := by
  cases h with | cons hx _ => exact hx

theorem trel2_inv {R : ∀ t, PArg Reg Empty ArmCond t → Val t → Prop} {t₁ t₂ : Ty}
    {pa : PArg Reg Empty ArmCond t₁} {pb : PArg Reg Empty ArmCond t₂}
    {va : Val t₁} {vb : Val t₂} (h : TRel R (as := [t₁, t₂]) (pa, pb, ()) (va, vb, ())) :
    R t₁ pa va ∧ R t₂ pb vb := by
  cases h with | cons hx h2 => cases h2 with | cons hy _ => exact ⟨hx, hy⟩

theorem trel3_inv {R : ∀ t, PArg Reg Empty ArmCond t → Val t → Prop} {t₁ t₂ t₃ : Ty}
    {pa : PArg Reg Empty ArmCond t₁} {pb : PArg Reg Empty ArmCond t₂} {pc : PArg Reg
      Empty ArmCond t₃}
    {va : Val t₁} {vb : Val t₂} {vc : Val t₃}
    (h : TRel R (as := [t₁, t₂, t₃]) (pa, pb, pc, ()) (va, vb, vc, ())) :
    R t₁ pa va ∧ R t₂ pb vb ∧ R t₃ pc vc := by
  cases h with | cons hx h2 => cases h2 with | cons hy h3 => cases h3 with | cons hz _ => exact ⟨hx,
    hy, hz⟩

private theorem armFrame_scratch_to_dst {s s' : MachineData} {d : XReg} {clob : FlagMask}
    (h : armMach.Frame armCondReads s s' armScratch [] clob) :
    armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob :=
  h.weaken (fun _ hr => List.mem_cons_of_mem _ hr) (fun v => v.elim)
    (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp)

theorem armFrame_scratch_trans {s₁ s₂ s₃ : MachineData}
    (h1 : armMach.Frame armCondReads s₁ s₂ armScratch [] maskNone)
    (h2 : armMach.Frame armCondReads s₂ s₃ armScratch [] maskNone) :
    armMach.Frame armCondReads s₁ s₃ armScratch [] maskNone :=
  (h1.trans h2).weaken
    (fun _ hr => by simp only [List.mem_append] at hr; rcases hr with h | h <;> exact h)
    (fun v => v.elim) rfl

theorem armFrame_scratch_wr {s s₁ s₂ : MachineData} {d : XReg}
    (h1 : armMach.Frame armCondReads s s₁ armScratch [] maskNone)
    (h2 : armMach.Frame armCondReads s₁ s₂ (.reg d :: armScratch) [] maskNone) :
    armMach.Frame armCondReads s s₂ (.reg d :: armScratch) [] maskNone :=
  ((armFrame_scratch_to_dst (d := d) h1).trans h2).weaken
    (fun r hr => by
      simp only [List.mem_append, List.mem_cons, armScratch, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with (h | h | h) | (h | h | h) <;> simp [h])
    (fun v => v.elim) rfl

/-- Strengthening of `GprHolds` guaranteeing bits `63:32` are zero when `n = 32`. -/
@[expose] def GprHoldsZ (regVal : BitVec 64) (n : Nat) (v : BitVec n) : Prop :=
  GprHolds regVal (.bits n) v ∧ (n = 32 → regVal = v.setWidth 64)

theorem GprHoldsZ.holds {regVal : BitVec 64} {n : Nat} {v : BitVec n}
    (h : GprHoldsZ regVal n v) : GprHolds regVal (.bits n) v := h.1

theorem GprHoldsZ.zero32 {regVal : BitVec 64} {v : BitVec 32}
    (h : GprHoldsZ regVal 32 v) : regVal = v.setWidth 64 := h.2 rfl

theorem armScratch_cons [Host] {d : Directive} {p : Program}
    {s₀ s : MachineData} {x : XReg} {v : BitVec 64} {Q : MachineData → Prop}
    (hx : XRegOrSp.reg x ∈ armScratch) (hd : s.dmem = s₀.dmem)
    (hfr : armMach.Frame armCondReads s₀ s armScratch [] maskNone)
    (hd_wp : _root_.Program.wp [d] (fun s' => s' = wr s x v) (fun _ _ => False) s)
    (hk : ∀ s' : MachineData, s' = wr s x v → s'.dmem = s₀.dmem →
      armMach.Frame armCondReads s₀ s' armScratch [] maskNone →
      _root_.Program.wp p Q (fun _ _ => False) s') :
    _root_.Program.wp (d :: p) Q (fun _ _ => False) s :=
  armWp_cons hd_wp fun s' hs' => hk s' hs' (hs' ▸ hd) (hs' ▸ armFrame_scratch_trans hfr
    (frame_wr x v hx maskNone))

theorem armWrDst_of_eq [Host] {c : List Directive} {n : Nat} (hn : n ≤ 64) (d : XReg)
    {s : MachineData} {val64 : BitVec 64} {target : BitVec n}
    (hwp : _root_.Program.wp c (fun s' => s' = wr s d val64) (fun _ _ => False) s)
    (hval : val64.setWidth n = target)
    (hvalZ : n = 32 → val64 = target.setWidth 64) :
    _root_.Program.wp c (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n target ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s :=
  armWp_mono hwp fun s' hs' => by
    subst hs'
    refine ⟨⟨⟨hn, by simpa [get_wr_same] using hval⟩, fun hn32 => by
      simpa [get_wr_same] using hvalZ hn32⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩

theorem armWrDst_after_scratch [Host] {c : List Directive} {n : Nat} (hn : n ≤ 64) (d : XReg)
    {s s₂ : MachineData} {val64 : BitVec 64} {target : BitVec n}
    (hwp : _root_.Program.wp c (fun s' => s' = wr s₂ d val64) (fun _ _ => False) s₂)
    (hd₂ : s₂.dmem = s.dmem)
    (hfr₂ : armMach.Frame armCondReads s s₂ armScratch [] maskNone)
    (hval : val64.setWidth n = target)
    (hvalZ : n = 32 → val64 = target.setWidth 64) :
    _root_.Program.wp c (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n target ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s₂ :=
  armWp_mono hwp fun s' hs' => by
    subst hs'
    refine ⟨⟨⟨hn, by simpa [get_wr_same] using hval⟩, fun hn32 => by
      simpa [get_wr_same] using hvalZ hn32⟩, hd₂,
      armFrame_scratch_wr hfr₂ (frame_wr d _ List.mem_cons_self maskNone)⟩

theorem armImmPool_wp [Host] {n : Nat} (hn : n ≤ 64) (d : XReg) (s : MachineData) (v : BitVec n) :
    _root_.Program.wp (emitClean (armMovImmI d (v.setWidth 64))) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n v ∧ armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s :=
  armWrDst_of_eq hn d (armMovImm_wp d (v.setWidth 64) s)
    (by rw [BitVec.setWidth_setWidth_of_le v hn, BitVec.setWidth_eq])
    (fun hn32 => by subst hn32; rfl)

theorem getLsbD_shiftMask_ge {n i : Nat} (hn : n = 8 ∨ n = 16) (hi : ¬ i < n) :
    (BitVec.ofNat 32 (n - 1)).getLsbD i = false := by
  change Nat.testBit ((n - 1) % 2 ^ 32) i = false
  rcases hn with rfl | rfl
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 7 % 2 ^ 32 < 2 ^ 8)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)))
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 15 % 2 ^ 32 < 2 ^ 16)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)))

private theorem armBoolArgs2_wp [Host]
    {pa pb : PArg Reg Empty ArmCond .bool} {va vb : Bool} {s : MachineData}
    {ca cb : List Instr} {ra rb : XReg}
    (ha : armBoolArgInIns .X16 pa = some (ca, ra))
    (hb : armBoolArgInIns .X17 pb = some (cb, rb))
    (hpa : armMach.PArgHolds s .bool pa va) (hpb : armMach.PArgHolds s .bool pb vb)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch) :
    _root_.Program.wp (emitClean (ca ++ cb)) (fun s' =>
      (s'.regs.getXReg ra).toBitVec.setWidth 8 = BitVec.ofNat 8 va.toNat ∧
      (s'.regs.getXReg rb).toBitVec.setWidth 8 = BitVec.ofNat 8 vb.toNat ∧
      s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' armScratch [] maskNone) (fun _ _ => False) s := by
  rw [emitClean_append]
  refine armWp_append (armBoolArgIn_wp ha hpa) ?_
  rintro s₁ ⟨hra₁, hdmem₁, hst₁, hfr₁⟩
  have hpb₁ : armMach.PArgHolds s₁ .bool pb vb :=
    Machine.PArgHolds.frame hfr₁ hpb (fun r hr => by
      subst hr; have hg := hgb r (by delta PArg.gprs; exact List.mem_cons_self)
      cases r with | SP => intro h; simp at h | reg x => simp [armScratch] at hg ⊢; exact hg.1)
      (fun v => v.elim) (fun c _ _ => by simp [maskNone])
  refine armWp_mono (armBoolArgIn_wp hb hpb₁) ?_
  rintro s₂ ⟨hrb₂, hdmem₂, hst₂, hfr₂⟩
  have hra₂ : (s₂.regs.getXReg ra).toBitVec.setWidth 8 = BitVec.ofNat 8 va.toNat := by
    cases pa with
    | vec vr => exact vr.elim
    | imm _ | flag _ =>
      cases ha
      have h16 := hfr₂.1 (.reg .X16) (fun h => by simp at h)
      simpa [get_reg] using (congrArg (BitVec.setWidth 8) h16).trans hra₁
    | gpr r => cases r with
      | SP => cases ha
      | reg x =>
        cases ha
        have hx := hfr₂.1 (.reg ra) (fun h => (xreg_ne_scratch_of_not_mem
          (hga (.reg ra) (by delta PArg.gprs; exact List.mem_cons_self))).2 (by simpa using h))
        simpa [get_reg] using (congrArg (BitVec.setWidth 8) hx).trans hra₁
  exact ⟨hra₂, hrb₂, hdmem₂.trans hdmem₁, hst₂.trans hst₁, armFrame_scratch2 hfr₁ hfr₂⟩

theorem armExt32_wp [Host] (signed : Bool) {n : Nat} (hn0 : 0 < n) (hn : n ≤ 32)
    (d src : XReg) (s : MachineData) (x : BitVec n)
    (hx : (s.regs.getXReg src).toBitVec.setWidth n = x) :
    _root_.Program.wp [armExt32 signed n d src] (fun s' =>
      s' = wr s d ((if signed then x.signExtend 32 else x.setWidth 32).setWidth 64))
      (fun _ _ => False) s := by
  cases signed
  · rw [show armExt32 false n d src = ins (.UBFM (zr d .W32) (zr src .W32) 0 (n - 1)) from rfl]
    exact armDirFallsTo_wp fun {_} p next jmp P hk => by
      simp only [t_step_simp]
      rw [evalUBFM_low (w := .W32) _ hn0 hn]
      simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_setWidth_of_le _ hn, hx];
        exact hk _ rfl
  · rw [show armExt32 true n d src = ins (.SBFM (zr d .W32) (zr src .W32) 0 (n - 1)) from rfl]
    exact armDirFallsTo_wp fun {_} p next jmp P hk => by
      simp only [t_step_simp]
      rw [evalSBFM_low (w := .W32) _ hn0 hn]
      simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_setWidth_of_le _ hn, hx];
        exact hk _ rfl

private theorem armDstWr_mono [Host] {c : List Directive} {s : MachineData}
    {d : XReg} {t : Ty} {v : Val t} {fClob : FlagMask}
    (h : _root_.Program.wp c (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) t v ∧ s'.dmem = s.dmem ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] fClob) (fun _ _ => False) s) :
    _root_.Program.wp c (fun s' =>
      (∃ rvs : Tup Val [t], rvs = (v, ()) ∧
        TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond t), ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] fClob) (fun _ _ => False) s :=
  armWp_mono h fun _ ⟨hv, hd, hfr⟩ => ⟨⟨(v, ()), rfl, .cons hv .nil⟩, hd, hfr⟩

theorem armMovRegDir_wp [Host] (w : RegWidth) (d rx : XReg) (s : MachineData) :
    _root_.Program.wp [ins (.ORR_s (zr d w) (xzr w) (sh rx))]
      (fun s' => s' = wr s d (((s.regs.getXReg rx).toBitVec.setWidth w.bits).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases w <;>
      (simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
        BitVec.zero_or,
         RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl)

theorem armUbfmLow64_wp [Host] {m : Nat} (hm0 : 0 < m) (hm : m ≤ 64)
    (d rx : XReg) (s : MachineData) :
    _root_.Program.wp [ins (.UBFM (zr d .W64) (zr rx .W64) 0 (m - 1))]
      (fun s' => s' = wr s d (((s.regs.getXReg rx).toBitVec.setWidth m).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    simp only [t_step_simp]; rw [evalUBFM_low (w := .W64) (n := m) _ hm0 hm]
    simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl

theorem armSbfmLow_wp [Host] (w : RegWidth) {m : Nat} (hm0 : 0 < m) (hm : m ≤ w.bits)
    (d rx : XReg) (s : MachineData) :
    _root_.Program.wp [ins (.SBFM (zr d w) (zr rx w) 0 (m - 1))]
      (fun s' => s' = wr s d
        ((((s.regs.getXReg rx).toBitVec.setWidth m).signExtend w.bits).setWidth 64))
      (fun _ _ => False) s := by
  cases w <;> exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
    simp only [t_step_simp]
    rw [evalSBFM_low (n := m) _ hm0 hm, BitVec.setWidth_setWidth_of_le _ hm]
    simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl

/-! ## 2. Boolean, conversion, unary, and binary ALU proofs -/

private theorem armBoolImm_wp [Host] (d : XReg) {P : Tup Val [.bool] → Prop} {s : MachineData}
    (res : Bool) (hP : P (res, ())) :
    _root_.Program.wp (emitClean (armMovImmI d (BitVec.ofNat 64 res.toNat))) (fun s' =>
      (∃ rvs, P rvs ∧
        TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
          ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s := by
  refine armWp_mono (armMovImm_wp d (BitVec.ofNat 64 res.toNat) s) ?_
  rintro s' rfl
  refine ⟨⟨(res, ()), hP, .cons ?_ .nil⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩
  delta Machine.PDstHolds GprHolds; dsimp only; rw [get_wr_same]; cases res <;> rfl

private theorem armBoolReg_wp [Host] (d : XReg) {P : Tup Val [.bool] → Prop} {s : MachineData}
    {res : Bool} {r : XReg}
    (hr : (s.regs.getXReg r).toBitVec.setWidth 8 = BitVec.ofNat 8 res.toNat) (hP : P (res, ())) :
    _root_.Program.wp (emitClean [armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh r))]) (fun s' =>
      (∃ rvs, P rvs ∧
        TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
          ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s := by
  simp only [emitClean_cons, emitClean_nil]
  refine armWp_mono (armMovRegDir_wp .W32 d r s) ?_
  rintro s' rfl
  refine ⟨⟨(res, ()), hP, .cons ?_ .nil⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩
  delta Machine.PDstHolds GprHolds; dsimp only
  simp only [get_wr_same, RegWidth.bits, MemWidth.bits,
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
  exact hr

private theorem armBoolFlag_wp [Host] (d : XReg) {P : Tup Val [.bool] → Prop} {s : MachineData}
    {res : Bool} (cond : ArmCond) (hcond : cond.interp s.status = res) (hP : P (res, ())) :
    _root_.Program.wp (emitClean [armCset64I d cond]) (fun s' =>
      (∃ rvs, P rvs ∧
        TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
          ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s := by
  simp only [emitClean_cons, emitClean_nil]
  refine armWp_mono (armCset64_wp d cond s) ?_
  rintro s' rfl
  refine ⟨⟨(res, ()), hP, .cons ?_ .nil⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩
  delta Machine.PDstHolds GprHolds; dsimp only; rw [get_wr_same, hcond]; cases res <;> rfl

private theorem armBoolEor1_wp [Host] (d : XReg) {P : Tup Val [.bool] → Prop} {s : MachineData}
    {a : Bool} {r : XReg}
    (hr : (s.regs.getXReg r).toBitVec.setWidth 8 = BitVec.ofNat 8 a.toNat) (hP : P (!a, ())) :
    _root_.Program.wp (emitClean [armIselInsI (.EOR_i (.low (.reg d) .W32) (zr r .W32)
      (.int64 1))])
      (fun s' =>
        (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
            ()) rvs) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ =>
          False) s := by
  simp only [emitClean_cons, emitClean_nil]
  refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
    simp only [t_step_simp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64,
      RegWidth.bits]
    exact hk _ rfl) ?_
  rintro s' rfl
  refine ⟨⟨(!a, ()), hP, .cons ?_ .nil⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩
  delta Machine.PDstHolds GprHolds; dsimp only; rw [get_reg, Reg64s.getXReg_setXReg_same]
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), setWidth8_xor,
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hr]
  cases a <;> decide

private theorem armBoolAndOrFlagGpr_wp [Host] (d : XReg) {P : Tup Val [.bool] → Prop}
    {s s₀ : MachineData} (isOr : Bool) (cond : ArmCond) (r : XReg) {vf vr : Bool}
    (hfr₀ : armMach.Frame armCondReads s s₀ armScratch [] maskNone)
    (hd₀ : s₀.dmem = s.dmem) (hcf : cond.interp s₀.status = vf)
    (hrr : (s₀.regs.getXReg r).toBitVec.setWidth 8 = BitVec.ofNat 8 vr.toNat)
    (hP : P (if isOr then (vr || vf, ()) else (vr && vf, ()))) :
    _root_.Program.wp (emitClean (if isOr then
        [armIselInsI (.CSINC (zr d .W32) (zr r .W32) (xzr .W32) (armNegCond cond).toKraken)]
      else [armIselInsI (.CSEL (zr d .W32) (zr r .W32) (xzr .W32) cond.toKraken)]))
      (fun s' =>
        (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
            ()) rvs) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ =>
          False) s₀ := by
  cases isOr
  · simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
    refine armWp_mono (armDirFallsTo_wp (d := ins (.CSEL (zr d .W32) (zr
      r .W32) (xzr .W32) cond.toKraken))
      (Q := fun s' => s' = wr s₀ d (if cond.interp s₀.status then
          ((s₀.regs.getXReg r).toBitVec.setWidth 32).setWidth 64 else 0#64))
      fun {_} p next jmp Q hk => by
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
        rw [show cond.toKraken.interp s₀.status = cond.interp s₀.status from rfl]
        cases hcnd : cond.interp s₀.status <;> exact hk _ (by simp [wr, hcnd])) ?_
    rintro s' rfl
    refine ⟨⟨(vr && vf, ()), hP, .cons ?_ .nil⟩, hd₀,
      armFrame_scratch_wr hfr₀ (frame_wr d _ List.mem_cons_self maskNone)⟩
    delta Machine.PDstHolds GprHolds; dsimp only; rw [get_wr_same, hcf]
    cases vf
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
      cases vr <;> decide
    · simp only [↓reduceIte, Bool.and_true]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
        BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hrr]
  · simp only [↓reduceIte, emitClean_cons, emitClean_nil]
    refine armWp_mono (armDirFallsTo_wp
      (d := ins (.CSINC (zr d .W32) (zr r .W32) (xzr .W32) (armNegCond cond).toKraken))
      (Q := fun s' => s' = wr s₀ d (if (armNegCond cond).interp s₀.status then
          ((s₀.regs.getXReg r).toBitVec.setWidth 32).setWidth 64 else (0#32 + 1#32).setWidth 64))
      fun {_} p next jmp Q hk => by
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
        rw [show (armNegCond cond).toKraken.interp s₀.status = (armNegCond cond).interp
          s₀.status from rfl]
        cases hcnd : (armNegCond cond).interp s₀.status <;> exact hk _ (by simp [wr, hcnd])) ?_
    rintro s' rfl
    refine ⟨⟨(vr || vf, ()), hP, .cons ?_ .nil⟩, hd₀,
      armFrame_scratch_wr hfr₀ (frame_wr d _ List.mem_cons_self maskNone)⟩
    delta Machine.PDstHolds GprHolds; dsimp only; rw [get_wr_same, armNegCond_interp, hcf]
    cases vf
    · simp only [Bool.not_false, ↓reduceIte, Bool.or_false,
        BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
        BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hrr]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_true]
      cases vr <;> decide

private theorem armBoolAndOrFlags_wp [Host] (d : XReg) {c : List Instr} {clob : FlagMask}
    {P : Tup Val [.bool] → Prop} {s : MachineData}
    (isOr : Bool) (c1 c2 : ArmCond) {v1 v2 : Bool}
    (h1 : c1.interp s.status = v1) (h2 : c2.interp s.status = v2)
    (hP : P (if isOr then (v1 || v2, ()) else (v1 && v2, ())))
    (hceq : c = (if c1 == c2 then [armCset64I d c1]
         else if c1 == armNegCond c2 then armMovImmI d (BitVec.ofNat 64 isOr.toNat)
         else armCset64I .X16 c1 :: (if isOr then
           [armIselInsI (.CSINC (zr d .W32) (zr .X16 .W32) (xzr .W32) (armNegCond c2).toKraken)]
         else [armIselInsI (.CSEL (zr d .W32) (zr .X16 .W32) (xzr .W32) c2.toKraken)])))
    (hclob : clob = maskNone) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rvs, P rvs ∧
        TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
          ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  subst hceq; subst hclob
  by_cases h12 : c1 == c2
  · simp only [h12, ↓reduceIte]
    have heq : c1 = c2 := beq_iff_eq.mp h12
    subst heq
    have hv : v1 = v2 := h1.symm.trans h2
    subst hv
    exact armBoolFlag_wp d c1 h1 (by cases isOr <;> cases v1 <;> simpa using hP)
  · simp only [h12, Bool.false_eq_true, ↓reduceIte]
    by_cases hneg : c1 == armNegCond c2
    · simp only [hneg, ↓reduceIte]
      have heq : c1 = armNegCond c2 := beq_iff_eq.mp hneg
      subst heq
      have hv : v1 = !v2 := by rw [← h1, ← h2, armNegCond_interp]
      subst hv
      exact armBoolImm_wp d isOr (by cases isOr <;> cases v2 <;> simpa using hP)
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte, emitClean_cons]
      refine armWp_cons (armCset64_wp .X16 c1 s) ?_
      rintro s₁ hs₁; subst hs₁
      have hfr₁ : armMach.Frame armCondReads s (wr s .X16 (BitVec.ofNat 64 (c1.interp
        s.status).toNat))
          armScratch [] maskNone :=
        frame_wr .X16 _ x16_mem_scratch maskNone
      have h16 :
          ((wr s .X16 (BitVec.ofNat 64 (c1.interp s.status).toNat)).regs.getXReg
            .X16).toBitVec.setWidth 8 =
          BitVec.ofNat 8 v1.toNat := by
        simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, h1]; cases v1 <;> rfl
      have hc2' : c2.interp s.status = v2 := h2
      have hres := armBoolAndOrFlagGpr_wp d isOr c2 .X16 hfr₁ rfl hc2' h16 hP
      cases isOr <;> simpa using hres

theorem armBoolOp_wp [Host] {sig : List Ty} (code : OpCode sig [.bool])
    (pas : Tup (PArg Reg Empty ArmCond) sig) (d : XReg) {c : List Instr} {clob : FlagMask}
    {vs : Tup Val sig} {P : Tup Val [.bool] → Prop} {s : MachineData}
    (hc : armBoolOpIns code pas d = some (c, clob)) (_ : XRegOrSp.reg d ∉ armScratch)
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty
        ArmCond .bool), ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  let hBoolImm := @armBoolImm_wp _ d P s
  let hBoolReg := @armBoolReg_wp _ d P s
  let hBoolFlag := @armBoolFlag_wp _ d P s
  let hBoolEor1 := @armBoolEor1_wp _ d P s
  let hAndOrFlagGpr := @armBoolAndOrFlagGpr_wp _ d P s
  let hAndOrFlags := @armBoolAndOrFlags_wp _ d c clob P s
  have hAndOr : ∀ (isOr : Bool) (pa pb : PArg Reg Empty ArmCond .bool) {a b : Bool},
      armBoolAndOrIns isOr pa pb d = some (c, clob) →
      (∀ r ∈ pa.gprs, r ∉ armScratch) → (∀ r ∈ pb.gprs, r ∉ armScratch) →
      armMach.PArgHolds s .bool pa a → armMach.PArgHolds s .bool pb b →
      P (if isOr then (a || b, ()) else (a && b, ())) →
      _root_.Program.wp (emitClean c) (fun s' =>
        (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
            ()) rvs) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
    intro isOr pa pb a b hco hga hgb hpa hpb hP
    have hImmEqR : ∀ {x y : Bool}, (x == isOr) = true →
        P (if isOr then (y || x, ()) else (y && x, ())) → P (isOr, ()) := by
      intro x y hx h; cases isOr <;> cases x <;> first | exact absurd hx (by decide) | simpa using h
    have hImmNeR : ∀ {x y : Bool}, ¬ (x == isOr) = true →
        P (if isOr then (y || x, ()) else (y && x, ())) → P (y, ()) := by
      intro x y hx h; cases isOr <;> cases x <;> first | exact absurd (by decide) hx | simpa using h
    have hImmEqL : ∀ {x y : Bool}, (x == isOr) = true →
        P (if isOr then (x || y, ()) else (x && y, ())) → P (isOr, ()) := by
      intro x y hx h; cases isOr <;> cases x <;> first | exact absurd hx (by decide) | simpa using h
    have hImmNeL : ∀ {x y : Bool}, ¬ (x == isOr) = true →
        P (if isOr then (x || y, ()) else (x && y, ())) → P (y, ()) := by
      intro x y hx h; cases isOr <;> cases x <;> first | exact absurd (by decide) hx | simpa using h
    have hfr0 : armMach.Frame armCondReads s s armScratch [] maskNone := armFrame_status_eq (fun _
      _ => rfl) rfl
    have fallback : ∀ {ca cb ra rb},
        armBoolArgInIns .X16 pa = some (ca, ra) → armBoolArgInIns .X17 pb = some (cb, rb) →
        c = ca ++ cb ++ [if isOr then armIselInsI (.ORR_s (zr d .W32) (zr ra .W32) (sh rb))
          else armIselInsI (.AND_s (zr d .W32) (zr ra .W32) (sh rb))] →
        clob = maskNone →
        _root_.Program.wp (emitClean c) (fun s' =>
          (∃ rvs, P rvs ∧
            TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
              ()) rvs) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
      intro ca cb ra rb ha hb rfl rfl
      cases isOr
      · simp only [Bool.false_eq_true, ↓reduceIte, emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (by
          rw [← emitClean_append]
          exact armBoolArgs2_wp ha hb hpa hpb hga hgb) ?_
        rintro s₂ ⟨hra, hrb, hd₂, _, hfr₂⟩
        refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero]
          exact hk _ rfl) ?_
        rintro s' rfl
        refine ⟨⟨(_, ()), hP, .cons ?_ .nil⟩, hd₂,
          armFrame_scratch_wr hfr₂ (frame_wr d _ List.mem_cons_self maskNone)⟩
        delta Machine.PDstHolds GprHolds; dsimp only; rw [get_reg, Reg64s.getXReg_setXReg_same]
        rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), setWidth8_and,
          BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hra,
          BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hrb]
        cases a <;> cases b <;> decide
      · simp only [↓reduceIte, emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (by
          rw [← emitClean_append]
          exact armBoolArgs2_wp ha hb hpa hpb hga hgb) ?_
        rintro s₂ ⟨hra, hrb, hd₂, _, hfr₂⟩
        refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero]
          exact hk _ rfl) ?_
        rintro s' rfl
        refine ⟨⟨(_, ()), hP, .cons ?_ .nil⟩, hd₂,
          armFrame_scratch_wr hfr₂ (frame_wr d _ List.mem_cons_self maskNone)⟩
        delta Machine.PDstHolds GprHolds; dsimp only; rw [get_reg, Reg64s.getXReg_setXReg_same]
        rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), setWidth8_or,
          BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hra,
          BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hrb]
        cases a <;> cases b <;> decide
    have hfbRun : (do
        let a ← armBoolArgInIns .X16 pa
        let b ← armBoolArgInIns .X17 pb
        some (a.1 ++ b.1 ++ [if isOr then armIselInsI (.ORR_s (zr d .W32) (zr a.2 .W32) (sh b.2))
          else armIselInsI (.AND_s (zr d .W32) (zr a.2 .W32) (sh b.2))], maskNone)) = some (c,
            clob) →
        _root_.Program.wp (emitClean c) (fun s' =>
          (∃ rvs, P rvs ∧
            TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
              ()) rvs) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s :=
            fun h => by
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, rfl, rfl⟩; exact fallback ha hb rfl rfl
    cases pa with
    | vec vr => exact vr.elim
    | gpr r => cases r with
      | SP => delta armBoolAndOrIns at hco; dsimp only at hco; exact hfbRun hco
      | reg ra => cases pb with
        | vec vr => exact vr.elim
        | flag cond =>
          delta armBoolAndOrIns at hco; dsimp only at hco
          rcases Option.some.inj hco with ⟨rfl, rfl⟩
          exact hAndOrFlagGpr isOr cond ra hfr0 rfl hpb
            (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa) hP
        | imm cb =>
          delta armBoolAndOrIns at hco; dsimp only at hco
          simp only [Machine.PArgHolds] at hpb; subst hpb
          have hra : (s.regs.getXReg ra).toBitVec.setWidth 8 = BitVec.ofNat 8 a.toNat := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa
          by_cases heq : cb == isOr
          · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
            rcases hco with ⟨rfl, rfl⟩
            exact hBoolImm isOr (hImmEqR heq hP)
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
            rcases hco with ⟨rfl, rfl⟩
            exact hBoolReg hra (hImmNeR heq hP)
        | gpr _ => delta armBoolAndOrIns at hco; dsimp only at hco; exact hfbRun hco
    | flag c1 => cases pb with
      | vec vr => exact vr.elim
      | gpr r2 => cases r2 with
        | SP => delta armBoolAndOrIns at hco; dsimp only at hco; exact hfbRun hco
        | reg rb =>
          delta armBoolAndOrIns at hco; dsimp only at hco
          rcases Option.some.inj hco with ⟨rfl, rfl⟩
          have hP' : P (if isOr then (b || a, ()) else (b && a, ())) := by
            cases isOr <;> simp only [Bool.and_comm, Bool.or_comm] <;> exact hP
          exact hAndOrFlagGpr isOr c1 rb hfr0 rfl hpa
            (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb) hP'
      | flag c2 =>
        delta armBoolAndOrIns at hco; dsimp only at hco; rcases Option.some.inj hco with ⟨rfl, rfl⟩
        exact hAndOrFlags isOr c1 c2 hpa hpb hP rfl rfl
      | imm cb =>
        delta armBoolAndOrIns at hco; dsimp only at hco
        simp only [Machine.PArgHolds] at hpb; subst hpb
        by_cases heq : cb == isOr
        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
          rcases hco with ⟨rfl, rfl⟩
          exact hBoolImm isOr (hImmEqR heq hP)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
          rcases hco with ⟨rfl, rfl⟩
          exact hBoolFlag c1 hpa (hImmNeR heq hP)
    | imm ca => cases pb with
      | vec vr => exact vr.elim
      | gpr r2 => cases r2 with
        | SP => delta armBoolAndOrIns at hco; dsimp only at hco; exact hfbRun hco
        | reg rb =>
          delta armBoolAndOrIns at hco; dsimp only at hco
          simp only [Machine.PArgHolds] at hpa; subst hpa
          have hrb : (s.regs.getXReg rb).toBitVec.setWidth 8 = BitVec.ofNat 8 b.toNat := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb
          by_cases heq : ca == isOr
          · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
            rcases hco with ⟨rfl, rfl⟩
            exact hBoolImm isOr (hImmEqL heq hP)
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
            rcases hco with ⟨rfl, rfl⟩
            exact hBoolReg hrb (hImmNeL heq hP)
      | flag c2 =>
        delta armBoolAndOrIns at hco; dsimp only at hco
        simp only [Machine.PArgHolds] at hpa; subst hpa
        by_cases heq : ca == isOr
        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
          rcases hco with ⟨rfl, rfl⟩
          exact hBoolImm isOr (hImmEqL heq hP)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
          rcases hco with ⟨rfl, rfl⟩
          exact hBoolFlag c2 hpb (hImmNeL heq hP)
      | imm _ => delta armBoolAndOrIns at hco; dsimp only at hco; exact hfbRun hco
  cases code with
  | copy _ =>
    rcases pas with ⟨pa, _⟩; rcases vs with ⟨b, _⟩
    have hpa := trel1_inv hrel; dsimp only [OpCode.wp] at hwp
    cases pa with
    | vec vr => exact vr.elim
    | gpr r => cases r with
      | SP => cases hc
      | reg x =>
        rcases Option.some.inj hc with ⟨rfl, rfl⟩
        exact hBoolReg (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa) hwp
    | imm cb =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩
      simp only [Machine.PArgHolds] at hpa; subst hpa
      exact hBoolImm cb hwp
    | flag cond =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩
      exact hBoolFlag cond hpa hwp
  | not _ =>
    rcases pas with ⟨pa, _⟩; rcases vs with ⟨a, _⟩
    have hpa := trel1_inv hrel; dsimp only [OpCode.wp, lift1] at hwp
    cases pa with
    | vec vr => exact vr.elim
    | imm cb =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩
      simp only [Machine.PArgHolds] at hpa; subst hpa
      exact hBoolImm (!cb) hwp
    | flag cond =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩
      have hpa' : cond.interp s.status = a := hpa
      exact hBoolFlag (armNegCond cond) (by rw [armNegCond_interp, hpa']) hwp
    | gpr r => cases r with
      | SP => cases hc
      | reg rx =>
        rcases Option.some.inj hc with ⟨rfl, rfl⟩
        exact hBoolEor1 (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa) hwp
  | and _ =>
    rcases pas with ⟨pa, pb, _⟩; rcases vs with ⟨a, b, _⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; dsimp only [OpCode.wp, lift2] at hwp
    have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by delta tupArgGprs; exact List.mem_append_left _ hr)
    have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by delta tupArgGprs; exact List.mem_append_right _ (List.mem_append_left _ hr))
    exact hAndOr false pa pb hc hga hgb hpa hpb hwp
  | or _ =>
    rcases pas with ⟨pa, pb, _⟩; rcases vs with ⟨a, b, _⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; dsimp only [OpCode.wp, lift2] at hwp
    have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by delta tupArgGprs; exact List.mem_append_left _ hr)
    have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by delta tupArgGprs; exact List.mem_append_right _ (List.mem_append_left _ hr))
    exact hAndOr true pa pb hc hga hgb hpa hpb hwp
  | xor _ =>
    rcases pas with ⟨pa, pb, _⟩; rcases vs with ⟨a, b, _⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; dsimp only [OpCode.wp, lift2] at hwp
    change armBoolXorIns pa pb d = some (c, clob) at hc
    have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by delta tupArgGprs; exact List.mem_append_left _ hr)
    have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by delta tupArgGprs; exact List.mem_append_right _ (List.mem_append_left _ hr))
    have fallback : ∀ {ca cb ra rb},
        armBoolArgInIns .X16 pa = some (ca, ra) → armBoolArgInIns .X17 pb = some (cb, rb) →
        c = ca ++ cb ++ [armIselInsI (.EOR_s (zr d .W32) (zr ra .W32) (sh rb))] →
        clob = maskNone →
        _root_.Program.wp (emitClean c) (fun s' =>
          (∃ rvs, P rvs ∧
            TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
              ()) rvs) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
      intro ca cb ra rb ha hb rfl rfl
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armBoolArgs2_wp ha hb hpa hpb hga hgb) ?_
      rintro s₂ ⟨hra, hrb, hd₂, _, hfr₂⟩
      refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
        simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero];
          exact hk _ rfl) ?_
      rintro s' rfl
      refine ⟨⟨(_, ()), hwp, .cons ?_ .nil⟩, hd₂,
        armFrame_scratch_wr hfr₂ (frame_wr d _ List.mem_cons_self maskNone)⟩
      delta Machine.PDstHolds GprHolds; dsimp only; rw [get_reg, Reg64s.getXReg_setXReg_same]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), setWidth8_xor,
        BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hra,
        BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hrb]
      cases a <;> cases b <;> decide
    have hfbRun : (do
        let a ← armBoolArgInIns .X16 pa
        let b ← armBoolArgInIns .X17 pb
        some (a.1 ++ b.1 ++ [armIselInsI (.EOR_s (zr d .W32) (zr a.2 .W32) (sh b.2))], maskNone)) =
          some (c, clob) →
        _root_.Program.wp (emitClean c) (fun s' =>
          (∃ rvs, P rvs ∧
            TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
              ()) rvs) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s :=
            fun h => by
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, rfl, rfl⟩; exact fallback ha hb rfl rfl
    cases pa with
    | vec vr => exact vr.elim
    | gpr r => cases r with
      | SP => delta armBoolXorIns at hc; dsimp only at hc; exact hfbRun hc
      | reg ra => cases pb with
        | vec vr => exact vr.elim
        | imm cb =>
          delta armBoolXorIns at hc; dsimp only at hc
          simp only [Machine.PArgHolds] at hpb; subst hpb
          have hra : (s.regs.getXReg ra).toBitVec.setWidth 8 = BitVec.ofNat 8 a.toNat := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa
          cases cb
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩; exact hBoolReg hra (by simpa using hwp)
          · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩; exact hBoolEor1 hra (by simpa [Bool.bne_true] using hwp)
        | gpr _ | flag _ => delta armBoolXorIns at hc; dsimp only at hc; exact hfbRun hc
    | flag c1 => cases pb with
      | vec vr => exact vr.elim
      | imm cb =>
        delta armBoolXorIns at hc; dsimp only at hc; simp only [Machine.PArgHolds] at hpb; subst hpb
        rcases Option.some.inj hc with ⟨rfl, rfl⟩
        have hpa' : c1.interp s.status = a := hpa
        cases cb
        · exact hBoolFlag c1 hpa' (by simpa using hwp)
        · exact hBoolFlag (armNegCond c1) (by rw [armNegCond_interp,
            hpa']) (by simpa [Bool.bne_true] using hwp)
      | gpr _ | flag _ => delta armBoolXorIns at hc; dsimp only at hc; exact hfbRun hc
    | imm ca => cases pb with
      | vec vr => exact vr.elim
      | gpr r2 => cases r2 with
        | SP => delta armBoolXorIns at hc; dsimp only at hc; exact hfbRun hc
        | reg rb =>
          delta armBoolXorIns at hc; dsimp only at hc
          simp only [Machine.PArgHolds] at hpa; subst hpa
          have hrb : (s.regs.getXReg rb).toBitVec.setWidth 8 = BitVec.ofNat 8 b.toNat := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb
          cases ca
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩; exact hBoolReg hrb (by simpa using hwp)
          · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩; exact hBoolEor1 hrb (by simpa [Bool.true_bne] using hwp)
      | flag c2 =>
        delta armBoolXorIns at hc; dsimp only at hc; simp only [Machine.PArgHolds] at hpa; subst hpa
        rcases Option.some.inj hc with ⟨rfl, rfl⟩
        have hpb' : c2.interp s.status = b := hpb
        cases ca
        · exact hBoolFlag c2 hpb' (by simpa using hwp)
        · exact hBoolFlag (armNegCond c2) (by rw [armNegCond_interp,
            hpb']) (by simpa [Bool.true_bne] using hwp)
      | imm _ => delta armBoolXorIns at hc; dsimp only at hc; exact hfbRun hc
  | _ => cases hc

theorem armCopyBits_wp [Host] {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    {pa : PArg Reg Empty ArmCond (.bits n)} {v : BitVec n} (d : XReg) {s : MachineData}
    {c : List Instr} {clob : FlagMask}
    (hc : armCopyBitsIns n pa d = some (c, clob)) (hp : armMach.PArgHolds s (.bits n) pa v) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n v ∧ armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  cases pa with
  | vec vr => exact vr.elim
  | imm cv =>
    delta armCopyBitsIns at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    simp only [Machine.PArgHolds] at hp; subst hp
    exact armImmPool_wp hn64 d s cv
  | gpr r => cases r with
    | SP => delta armCopyBitsIns at hc; cases hc
    | reg rx =>
      delta armCopyBitsIns at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
      have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = v := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hp.2
      exact armWrDst_of_eq hn64 d (armMovRegDir_wp (armWidthOf n) d rx s)
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw, hrx])
        (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])

theorem armZextOp_wp [Host] {m n : Nat} (pa : PArg Reg Empty ArmCond (.bits m))
    (d : XReg) {va : BitVec m} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armZextOpIns m n pa d = some (c, clob))
    (hp : armMach.PArgHolds s (.bits m) pa va) (hle : m ≤ n) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (va.setWidth n) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only [armZextOpIns] at hc; split at hc
  · simp at hc
  · rename_i hok; replace hok := not_not_eq_true hok
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] at hok
    rcases hok with ⟨⟨hm, hn⟩, _⟩
    have hn64 := mem_armWidths_le_64 hn
    cases pa with
    | vec vr => exact vr.elim
    | imm ca =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      simp only [Machine.PArgHolds] at hp; subst hp
      exact armImmPool_wp hn64 d s _
    | gpr r => cases r with
      | SP => cases hc
      | reg rx =>
        have hrx : (s.regs.getXReg rx).toBitVec.setWidth m = va := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hp.2
        rcases mem_armWidths hm with rfl | rfl | rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
          exact armWrDst_of_eq hn64 d (armUbfmLow64_wp (m := 8) (by decide) (by decide) d rx s)
            (by rw [BitVec.setWidth_setWidth_of_le _ hn64, hrx])
            (fun hn32 => by
              subst hn32; rw [hrx]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
        · simp only [show (16 == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
          exact armWrDst_of_eq hn64 d (armUbfmLow64_wp (m := 16) (by decide) (by decide) d rx s)
            (by rw [BitVec.setWidth_setWidth_of_le _ hn64, hrx])
            (fun hn32 => by
              subst hn32; rw [hrx]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
        · simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq,
              Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
          exact armWrDst_of_eq hn64 d (armMovRegDir_wp .W32 d rx s)
            (by simp only [RegWidth.bits]; rw [BitVec.setWidth_setWidth_of_le _ hn64, hrx])
            (fun hn32 => by
              subst hn32; simp only [RegWidth.bits, MemWidth.bits]; rw [hrx, BitVec.setWidth_eq])
        · simp only [show (64 == 8) = false from rfl, show (64 == 16) = false from rfl,
            show (64 == 32) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
          have hn64' : n = 64 := by rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> omega
          subst hn64'
          exact armWrDst_of_eq hn64 d (armMovRegDir_wp .W64 d rx s)
            (by simpa [BitVec.setWidth_eq] using hrx) (fun h => by cases h)

theorem armSextOp_wp [Host] {m n : Nat} (pa : PArg Reg Empty ArmCond (.bits m))
    (d : XReg) {va : BitVec m} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armSextOpIns m n pa d = some (c, clob))
    (hp : armMach.PArgHolds s (.bits m) pa va) (hle : m ≤ n) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (va.signExtend n) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only [armSextOpIns] at hc; split at hc
  · simp at hc
  · rename_i hok; replace hok := not_not_eq_true hok
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] at hok
    rcases hok with ⟨⟨hm, hn⟩, _⟩
    have hn64 := mem_armWidths_le_64 hn
    have hnw := mem_armWidths_le_armWidth hn
    cases pa with
    | vec vr => exact vr.elim
    | imm ca =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      simp only [Machine.PArgHolds] at hp; subst hp
      exact armImmPool_wp hn64 d s _
    | gpr r => cases r with
      | SP => cases hc
      | reg rx =>
        have hrx : (s.regs.getXReg rx).toBitVec.setWidth m = va := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hp.2
        have hse_trunc :
            (va.signExtend (armWidthOf n).bits).setWidth n = va.signExtend n := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
            show (i : Nat) < (armWidthOf n).bits by omega, decide_true, Bool.true_and]
        rcases mem_armWidths hm with rfl | rfl | rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
          exact armWrDst_of_eq hn64 d
            (armSbfmLow_wp (armWidthOf n) (m := 8) (by decide) (by omega) d rx s)
            (by rw [BitVec.setWidth_setWidth_of_le _ hn64, hrx, hse_trunc])
            (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])
        · simp only [show (16 == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
          exact armWrDst_of_eq hn64 d
            (armSbfmLow_wp (armWidthOf n) (m := 16) (by decide) (by omega) d rx s)
            (by rw [BitVec.setWidth_setWidth_of_le _ hn64, hrx, hse_trunc])
            (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])
        · simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq,
              Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
          exact armWrDst_of_eq hn64 d
            (armSbfmLow_wp (armWidthOf n) (m := 32) (by decide) (by omega) d rx s)
            (by rw [BitVec.setWidth_setWidth_of_le _ hn64, hrx, hse_trunc])
            (fun hn32 => by
              subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx, BitVec.signExtend_eq])
        · simp only [show (64 == 8) = false from rfl, show (64 == 16) = false from rfl,
            show (64 == 32) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
          have hn64' : n = 64 := by rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> omega
          subst hn64'
          exact armWrDst_of_eq hn64 d (armMovRegDir_wp .W64 d rx s)
            (by simpa [BitVec.setWidth_eq] using hrx) (fun h => by cases h)

theorem armTruncOp_wp [Host] {m n : Nat} (pa : PArg Reg Empty ArmCond (.bits m))
    (d : XReg) {va : BitVec m} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armTruncOpIns m n pa d = some (c, clob))
    (hp : armMach.PArgHolds s (.bits m) pa va) (hle : n ≤ m) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (va.setWidth n) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only [armTruncOpIns] at hc; split at hc
  · simp at hc
  · rename_i hok; replace hok := not_not_eq_true hok
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] at hok
    rcases hok with ⟨⟨_, hn⟩, _⟩
    have hn64 := mem_armWidths_le_64 hn
    have hnw := mem_armWidths_le_armWidth hn
    cases pa with
    | vec vr => exact vr.elim
    | imm ca =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      simp only [Machine.PArgHolds] at hp; subst hp
      exact armImmPool_wp hn64 d s _
    | gpr r => cases r with
      | SP => cases hc
      | reg rx =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        have hrx : (s.regs.getXReg rx).toBitVec.setWidth m = va := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hp.2
        exact armWrDst_of_eq hn64 d (armMovRegDir_wp (armWidthOf n) d rx s)
          (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw,
            ← BitVec.setWidth_setWidth_of_le (s.regs.getXReg rx).toBitVec hle, hrx])
          (fun hn32 => by
            subst hn32
            rw [show (armWidthOf 32).bits = 32 from rfl,
              ← BitVec.setWidth_setWidth_of_le (s.regs.getXReg rx).toBitVec hle, hrx])

theorem armOfBoolOp_wp [Host] {n : Nat} (pa : PArg Reg Empty ArmCond .bool)
    (d : XReg) {b : Bool} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armOfBoolOpIns n pa d = some (c, clob)) (hp : armMach.PArgHolds s .bool pa b) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (BitVec.ofNat n b.toNat) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only [armOfBoolOpIns] at hc; split at hc
  · simp at hc
  · rename_i hn; replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    have hn' := mem_armWidths hn
    cases pa with
    | vec vr => exact vr.elim
    | gpr r => cases r with
      | SP => cases hc
      | reg rx =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        have hrx : (s.regs.getXReg rx).toBitVec.setWidth 8 = BitVec.ofNat 8 b.toNat := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hp
        exact armWrDst_of_eq hn64 d (armUbfmLow64_wp (m := 8) (by decide) (by decide) d rx s)
          (by rw [BitVec.setWidth_setWidth_of_le _ hn64, hrx]
              cases b <;> rcases hn' with rfl | rfl | rfl | rfl <;> decide)
          (fun hn32 => by subst hn32; rw [hrx]; cases b <;> decide)
    | imm cb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      simp only [Machine.PArgHolds] at hp; subst hp
      have hsw : (BitVec.ofNat n cb.toNat).setWidth 64 = BitVec.ofNat 64 cb.toNat := by
        cases cb <;> rcases hn' with rfl | rfl | rfl | rfl <;> rfl
      rw [← hsw]; exact armImmPool_wp hn64 d s (BitVec.ofNat n cb.toNat)
    | flag cond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
      simp only [Machine.PArgHolds] at hp
      exact armWrDst_of_eq hn64 d (armCset64_wp d cond s)
        (by rw [hp]; cases b <;> rcases hn' with rfl | rfl | rfl | rfl <;> decide)
        (fun hn32 => by subst hn32; rw [hp]; cases b <;> rfl)


end LeanQbe.T.Arm64
