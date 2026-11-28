module

public import LeanQbe.T.Arm64.IselLemmas1

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 2

Weakest-precondition correctness invariants for core scalar `armOp` builders: `armBoolOp`,
`armCopyBits`, `armZextOp`, `armSextOp`, `armTruncOp`, `armOfBoolOp`, `armBinOp`, `neg`,
`not`, `armShiftOp`, and `armRotOp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-! ## 1. Operand-pair combinators & shared helpers -/

theorem not_not_eq_true {b : Bool} (h : ¬ ((!b) = true)) : b = true := by
  cases b <;> simp at h ⊢

theorem option_none_or_some {α : Type} (o : Option α) : o = none ∨ ∃ a, o = some a := by
  cases o <;> simp

theorem setWidth8_and (a b : BitVec 32) : (a &&& b).setWidth 8 = a.setWidth 8 &&& b.setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 32 by omega]
theorem setWidth8_or (a b : BitVec 32) : (a ||| b).setWidth 8 = a.setWidth 8 ||| b.setWidth 8 := by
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

theorem armFrame_scratch_to_dst {s s' : MachineData} {d : XReg} {clob : FlagMask}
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

theorem armFrame_scratch2 {s s₁ s₂ : MachineData}
    (h1 : armMach.Frame armCondReads s s₁ [.reg .X16] [] maskNone)
    (h2 : armMach.Frame armCondReads s₁ s₂ [.reg .X17] [] maskNone) :
    armMach.Frame armCondReads s s₂ armScratch [] maskNone :=
  (h1.trans h2).weaken (fun _ hx => hx) (fun v => v.elim) rfl

theorem x16_mem_scratch : XRegOrSp.reg .X16 ∈ armScratch := by simp [armScratch]
theorem x17_mem_scratch : XRegOrSp.reg .X17 ∈ armScratch := by simp [armScratch]

/-- Strengthening of `GprHolds` guaranteeing bits `63:32` are zero when `n = 32`. -/
@[expose] def GprHoldsZ (regVal : BitVec 64) (n : Nat) (v : BitVec n) : Prop :=
  GprHolds regVal (.bits n) v ∧ (n = 32 → regVal = v.setWidth 64)

theorem GprHoldsZ.holds {regVal : BitVec 64} {n : Nat} {v : BitVec n}
    (h : GprHoldsZ regVal n v) : GprHolds regVal (.bits n) v := h.1

theorem GprHoldsZ.zero32 {regVal : BitVec 64} {v : BitVec 32}
    (h : GprHoldsZ regVal 32 v) : regVal = v.setWidth 64 := h.2 rfl

theorem armScratch_cons [Host] {d : Directive} {p : _root_.Program}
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

theorem armArgs2_wp [Host] {n₁ n₂ : Nat} (hn₁ : n₁ ≤ 64) (hn₂ : n₂ ≤ 64)
    {pa : PArg Reg Empty ArmCond (.bits n₁)} {pb : PArg Reg Empty ArmCond (.bits n₂)}
    {va : BitVec n₁} {vb : BitVec n₂} {s : MachineData}
    {ca cb : List Instr} {ra rb : XReg}
    (ha : armArgInIns .X16 pa = some (ca, ra)) (hb : armArgInIns .X17 pb = some (cb, rb))
    (hpa : armMach.PArgHolds s (.bits n₁) pa va) (hpb : armMach.PArgHolds s (.bits n₂) pb vb)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch) :
    _root_.Program.wp (emitClean (ca ++ cb)) (fun s' =>
      (s'.regs.getXReg ra).toBitVec.setWidth n₁ = va ∧
      (s'.regs.getXReg rb).toBitVec.setWidth n₂ = vb ∧
      ra ≠ .X17 ∧ rb ≠ .X16 ∧
      s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' armScratch [] maskNone) (fun _ _ => False) s := by
  have hneA : ra ≠ .X17 := by
    cases pa with
    | vec vr => exact vr.elim
    | imm _ => simp [armArgInIns] at ha; rcases ha with ⟨rfl, rfl⟩; decide
    | gpr r => cases r with
      | SP => simp [armArgInIns] at ha
      | reg x =>
        simp [armArgInIns] at ha; rcases ha with ⟨rfl, rfl⟩
        exact (xreg_ne_scratch_of_not_mem (hga (.reg x) (by simp [PArg.gprs]))).2
  have hneB : rb ≠ .X16 := by
    cases pb with
    | vec vr => exact vr.elim
    | imm _ => simp [armArgInIns] at hb; rcases hb with ⟨rfl, rfl⟩; decide
    | gpr r => cases r with
      | SP => simp [armArgInIns] at hb
      | reg x =>
        simp [armArgInIns] at hb; rcases hb with ⟨rfl, rfl⟩
        exact (xreg_ne_scratch_of_not_mem (hgb (.reg x) (by simp [PArg.gprs]))).1
  rw [emitClean_append]
  refine armWp_append (armArgIn_wp hn₁ ha hpa) ?_
  rintro s₁ ⟨hra₁, hdmem₁, hst₁, hfr₁⟩
  have hpb₁ : armMach.PArgHolds s₁ (.bits n₂) pb vb :=
    Machine.PArgHolds.frame hfr₁ hpb (fun r hr => by
      subst hr; have hg := hgb r (by simp [PArg.gprs])
      cases r with | SP => intro h; simp at h | reg x => simp [armScratch] at hg ⊢; exact hg.1)
      (fun v => v.elim) (fun _ ht => nomatch ht)
  refine armWp_mono (armArgIn_wp hn₂ hb hpb₁) ?_
  rintro s₂ ⟨hrb₂, hdmem₂, hst₂, hfr₂⟩
  have hra₂ : (s₂.regs.getXReg ra).toBitVec.setWidth n₁ = va := by
    cases pa with
    | vec vr => exact vr.elim
    | imm _ =>
      simp [armArgInIns] at ha; rcases ha with ⟨rfl, rfl⟩
      have h16 := hfr₂.1 (.reg .X16) (fun h => by simp at h)
      simpa [get_reg] using (congrArg (BitVec.setWidth n₁) h16).trans hra₁
    | gpr r => cases r with
      | SP => simp [armArgInIns] at ha
      | reg x =>
        simp [armArgInIns] at ha; rcases ha with ⟨rfl, rfl⟩
        have hx := hfr₂.1 (.reg x) (fun h => (xreg_ne_scratch_of_not_mem
          (hga (.reg x) (by simp [PArg.gprs]))).2 (by simpa using h))
        simpa [get_reg] using (congrArg (BitVec.setWidth n₁) hx).trans hra₁
  exact ⟨hra₂, hrb₂, hneA, hneB, hdmem₂.trans hdmem₁, hst₂.trans hst₁, armFrame_scratch2 hfr₁ hfr₂⟩

theorem armBoolArgs2_wp [Host]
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
      subst hr; have hg := hgb r (by simp [PArg.gprs])
      cases r with | SP => intro h; simp at h | reg x => simp [armScratch] at hg ⊢; exact hg.1)
      (fun v => v.elim) (fun c _ _ => by simp [maskNone])
  refine armWp_mono (armBoolArgIn_wp hb hpb₁) ?_
  rintro s₂ ⟨hrb₂, hdmem₂, hst₂, hfr₂⟩
  have hra₂ : (s₂.regs.getXReg ra).toBitVec.setWidth 8 = BitVec.ofNat 8 va.toNat := by
    cases pa with
    | vec vr => exact vr.elim
    | imm _ | flag _ =>
      simp [armBoolArgInIns] at ha; rcases ha with ⟨rfl, rfl⟩
      have h16 := hfr₂.1 (.reg .X16) (fun h => by simp at h)
      simpa [get_reg] using (congrArg (BitVec.setWidth 8) h16).trans hra₁
    | gpr r => cases r with
      | SP => simp [armBoolArgInIns] at ha
      | reg x =>
        simp [armBoolArgInIns] at ha; rcases ha with ⟨rfl, rfl⟩
        have hx := hfr₂.1 (.reg x) (fun h => (xreg_ne_scratch_of_not_mem
          (hga (.reg x) (by simp [PArg.gprs]))).2 (by simpa using h))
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

theorem armDstWr_mono [Host] {c : List Directive} {s : MachineData}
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
  have hBoolImm : ∀ (res : Bool), P (res, ()) →
      _root_.Program.wp (emitClean (armMovImmI d (BitVec.ofNat 64 res.toNat))) (fun s' =>
        (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
            ()) rvs) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s :=
          by
    intro res hP
    refine armWp_mono (armMovImm_wp d (BitVec.ofNat 64 res.toNat) s) ?_
    rintro s' rfl
    refine ⟨⟨(res, ()), hP, .cons ?_ .nil⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩
    simp only [Machine.PDstHolds, GprHolds, get_wr_same]; cases res <;> rfl
  have hBoolReg : ∀ {res : Bool} {r : XReg},
      (s.regs.getXReg r).toBitVec.setWidth 8 = BitVec.ofNat 8 res.toNat → P (res, ()) →
      _root_.Program.wp (emitClean [armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh r))]) (fun s' =>
        (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
            ()) rvs) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s :=
          by
    intro res r hr hP
    simp only [emitClean_cons, emitClean_nil]
    refine armWp_mono (armMovRegDir_wp .W32 d r s) ?_
    rintro s' rfl
    refine ⟨⟨(res, ()), hP, .cons ?_ .nil⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩
    simp only [Machine.PDstHolds, GprHolds, get_wr_same, RegWidth.bits, MemWidth.bits,
      BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
      BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
    exact hr
  have hBoolFlag : ∀ {res : Bool} (cond : ArmCond),
      cond.interp s.status = res → P (res, ()) →
      _root_.Program.wp (emitClean [armCset64I d cond]) (fun s' =>
        (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
            ()) rvs) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s :=
          by
    intro res cond hcond hP
    simp only [emitClean_cons, emitClean_nil]
    refine armWp_mono (armCset64_wp d cond s) ?_
    rintro s' rfl
    refine ⟨⟨(res, ()), hP, .cons ?_ .nil⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩
    simp only [Machine.PDstHolds, GprHolds, get_wr_same, hcond]; cases res <;> rfl
  have hBoolEor1 : ∀ {a : Bool} {r : XReg},
      (s.regs.getXReg r).toBitVec.setWidth 8 = BitVec.ofNat 8 a.toNat → P (!a, ()) →
      _root_.Program.wp (emitClean [armIselInsI (.EOR_i (.low (.reg d) .W32) (zr r .W32)
        (.int64 1))])
        (fun s' =>
          (∃ rvs, P rvs ∧
            TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
              ()) rvs) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ =>
            False) s := by
    intro a r hr hP
    simp only [emitClean_cons, emitClean_nil]
    refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, ConstExpr.interp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64,
        RegWidth.bits]
      exact hk _ rfl) ?_
    rintro s' rfl
    refine ⟨⟨(!a, ()), hP, .cons ?_ .nil⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩
    simp only [Machine.PDstHolds, GprHolds, get_reg, Reg64s.getXReg_setXReg_same]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), setWidth8_xor,
      BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hr]
    cases a <;> decide
  have hAndOrFlagGpr : ∀ {s₀ : MachineData} (isOr : Bool) (cond : ArmCond) (r : XReg)
      {vf vr : Bool} (hfr₀ : armMach.Frame armCondReads s s₀ armScratch [] maskNone)
      (hd₀ : s₀.dmem = s.dmem) (hcf : cond.interp s₀.status = vf)
      (hrr : (s₀.regs.getXReg r).toBitVec.setWidth 8 = BitVec.ofNat 8 vr.toNat)
      (hP : P (if isOr then (vr || vf, ()) else (vr && vf, ()))),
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
    intro s₀ isOr cond r vf vr hfr₀ hd₀ hcf hrr hP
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
      simp only [Machine.PDstHolds, GprHolds, get_wr_same, hcf]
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
      simp only [Machine.PDstHolds, GprHolds, get_wr_same, armNegCond_interp, hcf]
      cases vf
      · simp only [Bool.not_false, ↓reduceIte, Bool.or_false,
          BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
          BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hrr]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_true]
        cases vr <;> decide
  have hAndOrFlags : ∀ (isOr : Bool) (c1 c2 : ArmCond) {v1 v2 : Bool},
      c1.interp s.status = v1 → c2.interp s.status = v2 →
      P (if isOr then (v1 || v2, ()) else (v1 && v2, ())) →
      c = (if c1 == c2 then [armCset64I d c1]
           else if c1 == armNegCond c2 then armMovImmI d (BitVec.ofNat 64 isOr.toNat)
           else armCset64I .X16 c1 :: (if isOr then
             [armIselInsI (.CSINC (zr d .W32) (zr .X16 .W32) (xzr .W32) (armNegCond c2).toKraken)]
           else [armIselInsI (.CSEL (zr d .W32) (zr .X16 .W32) (xzr .W32) c2.toKraken)])) →
      clob = maskNone →
      _root_.Program.wp (emitClean c) (fun s' =>
        (∃ rvs, P rvs ∧
          TRel (armMach.PDstHolds s') ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond .bool),
            ()) rvs) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
    intro isOr c1 c2 v1 v2 h1 h2 hP hceq hclob
    subst hceq; subst hclob
    by_cases h12 : c1 == c2
    · simp only [h12, ↓reduceIte]
      have heq : c1 = c2 := beq_iff_eq.mp h12
      subst heq
      have hv : v1 = v2 := h1.symm.trans h2
      subst hv
      exact hBoolFlag c1 h1 (by cases isOr <;> cases v1 <;> simpa using hP)
    · simp only [h12, Bool.false_eq_true, ↓reduceIte]
      by_cases hneg : c1 == armNegCond c2
      · simp only [hneg, ↓reduceIte]
        have heq : c1 = armNegCond c2 := beq_iff_eq.mp hneg
        subst heq
        have hv : v1 = !v2 := by rw [← h1, ← h2, armNegCond_interp]
        subst hv
        exact hBoolImm isOr (by cases isOr <;> cases v2 <;> simpa using hP)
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
        have hres := hAndOrFlagGpr isOr c2 .X16 hfr₁ rfl hc2' h16 hP
        cases isOr <;> simpa using hres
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
        simp only [Machine.PDstHolds, GprHolds, get_reg, Reg64s.getXReg_setXReg_same]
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
        simp only [Machine.PDstHolds, GprHolds, get_reg, Reg64s.getXReg_setXReg_same]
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
      | SP => dsimp only [armBoolAndOrIns] at hco; exact hfbRun hco
      | reg ra => cases pb with
        | vec vr => exact vr.elim
        | flag cond =>
          dsimp only [armBoolAndOrIns] at hco; rcases Option.some.inj hco with ⟨rfl, rfl⟩
          exact hAndOrFlagGpr isOr cond ra hfr0 rfl hpb
            (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa) hP
        | imm cb =>
          dsimp only [armBoolAndOrIns] at hco; simp only [Machine.PArgHolds] at hpb; subst hpb
          have hra : (s.regs.getXReg ra).toBitVec.setWidth 8 = BitVec.ofNat 8 a.toNat := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa
          by_cases heq : cb == isOr
          · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
            rcases hco with ⟨rfl, rfl⟩
            exact hBoolImm isOr (hImmEqR heq hP)
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
            rcases hco with ⟨rfl, rfl⟩
            exact hBoolReg hra (hImmNeR heq hP)
        | gpr _ => dsimp only [armBoolAndOrIns] at hco; exact hfbRun hco
    | flag c1 => cases pb with
      | vec vr => exact vr.elim
      | gpr r2 => cases r2 with
        | SP => dsimp only [armBoolAndOrIns] at hco; exact hfbRun hco
        | reg rb =>
          dsimp only [armBoolAndOrIns] at hco; rcases Option.some.inj hco with ⟨rfl, rfl⟩
          have hP' : P (if isOr then (b || a, ()) else (b && a, ())) := by
            cases isOr <;> simp only [Bool.and_comm, Bool.or_comm] <;> exact hP
          exact hAndOrFlagGpr isOr c1 rb hfr0 rfl hpa
            (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb) hP'
      | flag c2 =>
        dsimp only [armBoolAndOrIns] at hco; rcases Option.some.inj hco with ⟨rfl, rfl⟩
        exact hAndOrFlags isOr c1 c2 hpa hpb hP rfl rfl
      | imm cb =>
        dsimp only [armBoolAndOrIns] at hco; simp only [Machine.PArgHolds] at hpb; subst hpb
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
        | SP => dsimp only [armBoolAndOrIns] at hco; exact hfbRun hco
        | reg rb =>
          dsimp only [armBoolAndOrIns] at hco; simp only [Machine.PArgHolds] at hpa; subst hpa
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
        dsimp only [armBoolAndOrIns] at hco; simp only [Machine.PArgHolds] at hpa; subst hpa
        by_cases heq : ca == isOr
        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
          rcases hco with ⟨rfl, rfl⟩
          exact hBoolImm isOr (hImmEqL heq hP)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
          rcases hco with ⟨rfl, rfl⟩
          exact hBoolFlag c2 hpb (hImmNeL heq hP)
      | imm _ => dsimp only [armBoolAndOrIns] at hco; exact hfbRun hco
  cases code with
  | copy _ =>
    rcases pas with ⟨pa, _⟩; rcases vs with ⟨b, _⟩
    have hpa := trel1_inv hrel; dsimp only [OpCode.wp] at hwp
    dsimp only [armBoolOpIns] at hc
    cases pa with
    | vec vr => exact vr.elim
    | gpr r => cases r with
      | SP => simp at hc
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
    dsimp only [armBoolOpIns] at hc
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
      | SP => simp at hc
      | reg rx =>
        rcases Option.some.inj hc with ⟨rfl, rfl⟩
        exact hBoolEor1 (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa) hwp
  | and _ =>
    rcases pas with ⟨pa, pb, _⟩; rcases vs with ⟨a, b, _⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; dsimp only [OpCode.wp, lift2] at hwp
    dsimp only [armBoolOpIns] at hc
    have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by cases pa <;> simp [PArg.gprs, tupArgGprs] at hr ⊢; exact Or.inl hr)
    have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by cases pa <;> cases pb <;> simp [PArg.gprs, tupArgGprs] at hr ⊢ <;>
        first | exact hr | exact Or.inl hr | exact Or.inr hr)
    exact hAndOr false pa pb hc hga hgb hpa hpb hwp
  | or _ =>
    rcases pas with ⟨pa, pb, _⟩; rcases vs with ⟨a, b, _⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; dsimp only [OpCode.wp, lift2] at hwp
    dsimp only [armBoolOpIns] at hc
    have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by cases pa <;> simp [PArg.gprs, tupArgGprs] at hr ⊢; exact Or.inl hr)
    have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by cases pa <;> cases pb <;> simp [PArg.gprs, tupArgGprs] at hr ⊢ <;>
        first | exact hr | exact Or.inl hr | exact Or.inr hr)
    exact hAndOr true pa pb hc hga hgb hpa hpb hwp
  | xor _ =>
    rcases pas with ⟨pa, pb, _⟩; rcases vs with ⟨a, b, _⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; dsimp only [OpCode.wp, lift2] at hwp
    dsimp only [armBoolOpIns] at hc
    have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by cases pa <;> simp [PArg.gprs, tupArgGprs] at hr ⊢; exact Or.inl hr)
    have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
      hargs r (by cases pa <;> cases pb <;> simp [PArg.gprs, tupArgGprs] at hr ⊢ <;>
        first | exact hr | exact Or.inl hr | exact Or.inr hr)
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
      simp only [Machine.PDstHolds, GprHolds, get_reg, Reg64s.getXReg_setXReg_same]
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
      | SP => dsimp only [armBoolXorIns] at hc; exact hfbRun hc
      | reg ra => cases pb with
        | vec vr => exact vr.elim
        | imm cb =>
          dsimp only [armBoolXorIns] at hc; simp only [Machine.PArgHolds] at hpb; subst hpb
          have hra : (s.regs.getXReg ra).toBitVec.setWidth 8 = BitVec.ofNat 8 a.toNat := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa
          cases cb
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩; exact hBoolReg hra (by simpa using hwp)
          · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩; exact hBoolEor1 hra (by simpa [Bool.bne_true] using hwp)
        | gpr _ | flag _ => dsimp only [armBoolXorIns] at hc; exact hfbRun hc
    | flag c1 => cases pb with
      | vec vr => exact vr.elim
      | imm cb =>
        dsimp only [armBoolXorIns] at hc; simp only [Machine.PArgHolds] at hpb; subst hpb
        rcases Option.some.inj hc with ⟨rfl, rfl⟩
        have hpa' : c1.interp s.status = a := hpa
        cases cb
        · exact hBoolFlag c1 hpa' (by simpa using hwp)
        · exact hBoolFlag (armNegCond c1) (by rw [armNegCond_interp,
            hpa']) (by simpa [Bool.bne_true] using hwp)
      | gpr _ | flag _ => dsimp only [armBoolXorIns] at hc; exact hfbRun hc
    | imm ca => cases pb with
      | vec vr => exact vr.elim
      | gpr r2 => cases r2 with
        | SP => dsimp only [armBoolXorIns] at hc; exact hfbRun hc
        | reg rb =>
          dsimp only [armBoolXorIns] at hc; simp only [Machine.PArgHolds] at hpa; subst hpa
          have hrb : (s.regs.getXReg rb).toBitVec.setWidth 8 = BitVec.ofNat 8 b.toNat := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb
          cases ca
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩; exact hBoolReg hrb (by simpa using hwp)
          · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩; exact hBoolEor1 hrb (by simpa [Bool.true_bne] using hwp)
      | flag c2 =>
        dsimp only [armBoolXorIns] at hc; simp only [Machine.PArgHolds] at hpa; subst hpa
        rcases Option.some.inj hc with ⟨rfl, rfl⟩
        have hpb' : c2.interp s.status = b := hpb
        cases ca
        · exact hBoolFlag c2 hpb' (by simpa using hwp)
        · exact hBoolFlag (armNegCond c2) (by rw [armNegCond_interp,
            hpb']) (by simpa [Bool.true_bne] using hwp)
      | imm _ => dsimp only [armBoolXorIns] at hc; exact hfbRun hc
  | _ => delta armBoolOpIns at hc; cases hc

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
    simp only [armCopyBitsIns, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    simp only [Machine.PArgHolds] at hp; subst hp
    exact armImmPool_wp hn64 d s cv
  | gpr r => cases r with
    | SP => simp [armCopyBitsIns] at hc
    | reg rx =>
      simp only [armCopyBitsIns, Option.some.injEq, Prod.mk.injEq] at hc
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
      | SP => simp at hc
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
      | SP => simp at hc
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
      | SP => simp at hc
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
      | SP => simp at hc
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

@[expose]
def armBinEval (k : ArmBinK) {m : Nat} : BitVec m → BitVec m → BitVec m :=
  match k with
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)
  | .and => (· &&& ·) | .or => (· ||| ·) | .xor => (· ^^^ ·)

theorem armBinDir_wp [Host] (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    _root_.Program.wp [armBinDir k w d ra rb] (fun s' =>
      s' = wr s d ((armBinEval k
        ((s.regs.getXReg ra).toBitVec.setWidth w.bits)
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases k <;> cases w <;>
      (simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero,
         BitVec.shiftLeft_zero, BitVec.add_zero, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq];
       exact hk _ rfl)

private theorem find?_some_prop2 {α : Type} (p : α → Bool) :
    ∀ {l : List α} {a : α}, l.find? p = some a → p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    simp only [List.find?] at h
    split at h
    · cases h; assumption
    · exact find?_some_prop2 p h

private theorem bv_mul_pow2 {n : Nat} (x : BitVec n) {k : Nat} (hk : k < n) :
    x * (1#n <<< k) = x <<< k := by
  have hpow : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have h1 : 1 < 2 ^ n := Nat.one_lt_pow (by omega) (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]

theorem armAddShiftLslDir_wp [Host] (w : RegWidth) (d ra rb : XReg)
    (amt : Nat) (hlt : amt < w.bits) (s : MachineData) :
    _root_.Program.wp
      [ins (.ADD_s (zr d w) (zr ra w) { reg := zr rb w, amount := Int64.ofNat amt, shift := .LSL })]
      (fun s' => s' = wr s d
        ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) +
          (((s.regs.getXReg rb).toBitVec.setWidth w.bits) <<< amt)).setWidth 64))
      (fun _ _ => False) s := by
  have hamt : (Int64.ofNat amt).toInt.toNat = amt := by
    have hlt64 : amt < 64 := Nat.lt_of_lt_of_le hlt (by cases w <;> decide)
    rw [Int64.toInt_ofNat_of_lt (by omega : amt < 2 ^ 63), Int.toNat_natCast]
  cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, hamt, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      exact hk _ rfl

theorem armShiftImmDir_wp [Host] (k : ArmShiftK) (w : RegWidth) (d ra : XReg)
    (amt : Nat) (hlt : amt < w.bits) (s : MachineData) :
    _root_.Program.wp [match k with
      | .shl => ins (.UBFM (zr d w) (zr ra w) ((w.bits - amt) % w.bits) (w.bits - 1 - amt))
      | .lshr => ins (.UBFM (zr d w) (zr ra w) amt (w.bits - 1))
      | .ashr => ins (.SBFM (zr d w) (zr ra w) amt (w.bits - 1))]
      (fun s' => s' = wr s d ((match k with
        | .shl => ((s.regs.getXReg ra).toBitVec.setWidth w.bits) <<< amt
        | .lshr => ((s.regs.getXReg ra).toBitVec.setWidth w.bits) >>> amt
        | .ashr => ((s.regs.getXReg ra).toBitVec.setWidth w.bits).sshiftRight amt).setWidth 64))
      (fun _ _ => False) s := by
  cases k <;> cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp]
      try rw [evalUBFM_lsl _ hlt]
      try rw [evalUBFM_lsr _ hlt]
      try rw [evalSBFM_asr _ hlt]
      simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl

private theorem bv_not0_sub_eq_not {n : Nat} (vb : BitVec n) : (~~~0#n) - vb = ~~~vb := by
  apply BitVec.eq_of_toNat_eq
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hlt := vb.isLt
  simp [BitVec.toNat_not, BitVec.toNat_sub]
  rw [show 2 ^ n - vb.toNat + (2 ^ n - 1) = (2 ^ n - 1 - vb.toNat) + 2 ^ n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem armOrnNotDir_wp [Host] (w : RegWidth) (d rx : XReg) (s : MachineData) :
    _root_.Program.wp [ins (.ORN_s (zr d w) (xzr w) (sh rx))]
      (fun s' => s' = wr s d ((~~~(s.regs.getXReg rx).toBitVec.setWidth w.bits).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp P hk => by
    cases w <;>
      (simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
         BitVec.zero_or, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl)

private theorem armAddSubImm_wp [Host] {n : Nat} (hn : n ≤ 64) (isSub : Bool) (w : RegWidth)
    (d rx : XReg) (c : BitVec n) (ei : ExtOrImmReg) (hei : armImm12? c = some ei)
    (s : MachineData) :
    _root_.Program.wp [ins (if isSub then .SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei
      else .ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei)]
      (fun s' => s' = wr s d ((if isSub then
          (s.regs.getXReg rx).toBitVec.setWidth w.bits - c.setWidth w.bits
        else
          (s.regs.getXReg rx).toBitVec.setWidth w.bits + c.setWidth w.bits).setWidth 64))
      (fun _ _ => False) s := by
  cases isSub <;> refine armDirFallsTo_wp fun {_} p next jmp Q hk => ?_
  · have himm := armImm12_some hn hei w p s.regs
    dsimp only [ExtOrImmReg.interp] at himm
    cases w <;>
      (simp only [↓reduceIte, Bool.false_eq_true, t_step_simp] at himm ⊢
       rw [himm]
       simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
       exact hk _ rfl)
  · have himm := armImm12_some hn hei w p s.regs
    dsimp only [ExtOrImmReg.interp] at himm
    cases w <;>
      (simp only [↓reduceIte, t_step_simp] at himm ⊢
       rw [himm]
       simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
       exact hk _ rfl)

theorem armSubNegDir_wp [Host] (w : RegWidth) (d rx : XReg) (s : MachineData) :
    _root_.Program.wp [ins (.SUB_s (zr d w) (xzr w) (sh rx))]
      (fun s' => s' = wr s d ((-(s.regs.getXReg rx).toBitVec.setWidth w.bits).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp P hk => by
    cases w <;>
      (simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
         BitVec.zero_sub, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl)

theorem armAddSubImmI_wp [Host] {n : Nat} (hn : n ≤ 64) {w : RegWidth} (hw : n ≤ w.bits)
    (hw32 : n = 32 → w = .W32) (isSub : Bool) (d rx : XReg) (c : BitVec n) {dir : Instr}
    (h : armAddSubImmI? isSub w d rx c = some dir) (s : MachineData) :
    _root_.Program.wp [Kraken.Directive.instr dir] (fun s' =>
      ∃ val64 : BitVec 64, s' = wr s d val64 ∧
        val64.setWidth n =
          (if isSub then (s.regs.getXReg rx).toBitVec.setWidth n - c
           else (s.regs.getXReg rx).toBitVec.setWidth n + c) ∧
        (n = 32 →
          val64 = (if isSub then (s.regs.getXReg rx).toBitVec.setWidth 32 - c.setWidth 32
            else (s.regs.getXReg rx).toBitVec.setWidth 32 + c.setWidth 32).setWidth 64))
      (fun _ _ => False) s := by
  dsimp only [armAddSubImmI?] at h
  have hrw : ((s.regs.getXReg rx).toBitVec.setWidth w.bits).setWidth n =
      (s.regs.getXReg rx).toBitVec.setWidth n := BitVec.setWidth_setWidth_of_le _ hw
  have hcw : (c.setWidth w.bits).setWidth n = c := by
    rw [BitVec.setWidth_setWidth_of_le _ hw, BitVec.setWidth_eq]
  have hncw : ((-c).setWidth w.bits).setWidth n = -c := by
    rw [BitVec.setWidth_setWidth_of_le _ hw, BitVec.setWidth_eq]
  cases hc : armImm12? c with
  | some ei =>
    simp only [hc, Option.some.injEq] at h
    subst h
    refine armWp_mono (armAddSubImm_wp hn isSub w d rx c ei hc s) ?_
    rintro s' rfl
    refine ⟨_, rfl, ?_, fun hn32 => by
      subst hn32; cases hw32 rfl; cases isSub <;> simp [BitVec.setWidth_eq]⟩
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte,
      BitVec.setWidth_setWidth_of_le _ hn]
    · rw [← hrw, ← hcw]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]
    · rw [setWidth_sub_of_le hw, hrw, hcw]
  | none =>
    cases hnc : armImm12? (-c) with
    | none => simp [hc, hnc] at h
    | some ei =>
      simp only [hc, hnc, Option.some.injEq] at h
      subst h
      have hdir : (if isSub then Operation.ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei
          else Operation.SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei) =
          (if !isSub then Operation.SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei
          else Operation.ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei) := by
        cases isSub <;> rfl
      have hwp := armAddSubImm_wp hn (!isSub) w d rx (-c) ei hnc s
      rw [show [ins (if !isSub then Operation.SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei
          else Operation.ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei)] =
          [Kraken.Directive.instr (armIselInsI (if isSub then
            Operation.ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei
          else Operation.SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei))] by
        rw [← hdir]] at hwp
      refine armWp_mono hwp ?_
      rintro s' rfl
      refine ⟨_, rfl, ?_, fun hn32 => by
        subst hn32; cases hw32 rfl
        cases isSub <;> simp [BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.neg_neg]⟩
      cases isSub <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        BitVec.setWidth_setWidth_of_le _ hn]
      · rw [setWidth_sub_of_le hw, hrw, hncw, BitVec.sub_neg]
      · have hadd : ((s.regs.getXReg rx).toBitVec.setWidth w.bits + (-c).setWidth w.bits).setWidth
            n = (s.regs.getXReg rx).toBitVec.setWidth n + (-c) := by
          rw [← hrw, ← hncw]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]
        rw [hadd, BitVec.sub_eq_add_neg]

theorem int64_toInt_ofBitVec_setWidth (w : RegWidth) (c64 : BitVec 64) :
    BitVec.ofInt w.bits (Int64.toInt (Int64.ofBitVec c64)) = c64.setWidth w.bits := by
  rw [Int64.toInt_ofBitVec]
  cases w
  · apply BitVec.eq_of_toNat_eq
    simp only [RegWidth.bits, MemWidth.bits, BitVec.toNat_ofInt, BitVec.toNat_setWidth]
    have hcond := BitVec.toInt_eq_toNat_cond c64
    have hlt := c64.isLt
    split at hcond <;> omega
  · simp [BitVec.ofInt_toInt]

theorem armLogicImm_wp [Host] (k : ArmBinK) (w : RegWidth) (d rx : XReg)
    (c64 : BitVec 64) (dir : Instr)
    (hdir : armLogicImmDirI k w d rx (Int64.ofBitVec c64) = some dir) (s : MachineData) :
    _root_.Program.wp [Kraken.Directive.instr dir]
      (fun s' => s' = wr s d ((armBinEval k
        ((s.regs.getXReg rx).toBitVec.setWidth w.bits)
        (c64.setWidth w.bits)).setWidth 64))
      (fun _ _ => False) s := by
  cases k with
  | add | sub | mul => simp [armLogicImmDirI] at hdir
  | and | or | xor =>
    simp only [armLogicImmDirI, Option.some.injEq] at hdir; subst hdir
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      cases w
      · simp only [t_step_simp, ConstExpr.interp]
        rw [int64_toInt_ofBitVec_setWidth]
        exact hk _ rfl
      · simp only [t_step_simp, ConstExpr.interp]
        rw [int64_toInt_ofBitVec_setWidth]
        simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
        exact hk _ rfl

theorem armBinOp_wp [Host] (k : ArmBinK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armBinOpIns k n pa pb d = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only [armBinOpIns] at hc; split at hc
  · simp at hc
  · rename_i hn; replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    have hnw := mem_armWidths_le_armWidth hn
    have hset : ∀ x y : BitVec (armWidthOf n).bits,
        x.setWidth n = va → y.setWidth n = vb →
        ((armBinEval k x y).setWidth 64).setWidth n = armBinEval k va vb := fun x y hx hy => by
      rw [BitVec.setWidth_setWidth_of_le _ hn64]
      rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> cases k <;> simp only
        [armBinEval] at hx hy ⊢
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
    have fallback : ∀ {ca ra cb rb},
        armArgInIns .X16 pa = some (ca, ra) → armArgInIns .X17 pb = some (cb, rb) →
        c = ca ++ cb ++ [armBinDirI k (armWidthOf n) d ra rb] → clob = maskNone →
        _root_.Program.wp (emitClean c) (fun s' =>
          GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
          armMach.mem s' = armMach.mem s ∧ armMach.Frame armCondReads s s' (.reg d :: armScratch)
            [] clob)
          (fun _ _ => False) s := by
      intro ca ra cb rb ha hb hceq hclob; subst hceq; subst hclob
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
      rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
      exact armWrDst_after_scratch hn64 d (armBinDir_wp k (armWidthOf n) d ra rb s₂) hd₂ hfr₂
        (hset _ _ (by rwa [BitVec.setWidth_setWidth_of_le _ hnw])
          (by rwa [BitVec.setWidth_setWidth_of_le _ hnw]))
        (hsetZ _ _ (by rwa [BitVec.setWidth_setWidth_of_le _ hnw])
          (by rwa [BitVec.setWidth_setWidth_of_le _ hnw]))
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
        c = [dir] → clob = maskNone →
        _root_.Program.wp (emitClean c) (fun s' =>
          GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
          armMach.mem s' = armMach.mem s ∧ armMach.Frame armCondReads s s' (.reg d :: armScratch)
            [] clob)
          (fun _ _ => False) s := by
      intro isSub isSwap hvalid rx imm dir hdir hk' hps hc' hclob
      subst hc'; subst hclob
      simp only [emitClean_cons, emitClean_nil]
      refine armWp_mono (armAddSubImmI_wp hn64 hnw (fun e => e ▸ rfl) isSub d rx imm hdir s) ?_
      rintro s' ⟨val64, rfl, hval, hvalZ⟩
      refine ⟨⟨⟨hn64, ?_⟩, fun hn32 => ?_⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩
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
      · have hz := hvalZ hn32
        subst hn32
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
    have logicImmStep : ∀ (isSwap : Bool) (rx : XReg) (imm : BitVec n) (wlog : RegWidth)
        (c64 : BitVec 64) {dir : Instr},
        (k = .and ∨ k = .or ∨ k = .xor) →
        (wlog = armWidthOf n ∨ (n = 8 ∨ n = 16) ∧ wlog = .W32) →
        c64.setWidth n = imm →
        (n = 32 → c64.setWidth 32 = imm.setWidth 32) →
        armLogicImmDirI k wlog d rx (Int64.ofBitVec c64) = some dir →
        (if isSwap then
          (armMach.PArgHolds s (.bits n) (.imm imm) va ∧
            armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) vb)
         else
          (armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) va ∧
            armMach.PArgHolds s (.bits n) (.imm imm) vb)) →
        c = [dir] → clob = maskNone →
        _root_.Program.wp (emitClean c) (fun s' =>
          GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob)
          (fun _ _ => False) s := by
      intro isSwap rx imm wlog c64 dir hklog hwlog hc64 hc64_32 hdir hps hc' hclob
      subst hc'; subst hclob
      simp only [emitClean_cons, emitClean_nil]
      have hcomm : ∀ {m : Nat} (x y : BitVec m),
          armBinEval k x y = armBinEval k y x := by
        intro m x y; rcases hklog with rfl | rfl | rfl <;>
          simp only [armBinEval, BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm]
      have hnwl : n ≤ wlog.bits := by
        rcases hwlog with rfl | ⟨hn816, rfl⟩
        · exact hnw
        · rcases hn816 with rfl | rfl <;> decide
      have himmw : (c64.setWidth wlog.bits).setWidth n = imm := by
        rw [BitVec.setWidth_setWidth_of_le _ hnwl, hc64]
      have hsetWlog : ∀ x y : BitVec wlog.bits,
          x.setWidth n = va → y.setWidth n = vb →
          ((armBinEval k x y).setWidth 64).setWidth n = armBinEval k va vb := fun x y hx hy => by
        rw [BitVec.setWidth_setWidth_of_le _ hn64]
        subst hx hy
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
      refine armWrDst_of_eq hn64 d
        (armLogicImm_wp k wlog d rx c64 dir hdir s) ?_ ?_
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
    have hfbRun : (armArgInIns .X16 pa >>= fun a => armArgInIns .X17 pb >>= fun b =>
        some (a.1 ++ b.1 ++ [armBinDirI k (armWidthOf n) d a.2 b.2], maskNone)) = some (c, clob) →
        _root_.Program.wp (emitClean c)
        (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
          armMach.mem s' = armMach.mem s ∧ armMach.Frame armCondReads s s' (.reg d :: armScratch)
            [] clob)
          (fun _ _ => False) s := fun h => by
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, rfl, rfl⟩; exact fallback ha hb rfl rfl
    have armMulRegImm_wp : ∀ (r : XReg) (imm : BitVec n) {vr : BitVec n},
        (s.regs.getXReg r).toBitVec.setWidth n = vr → XRegOrSp.reg r ∉ armScratch →
        _root_.Program.wp (emitClean (armMulRegImmIns (armWidthOf n) d r imm)) (fun s' =>
          GprHoldsZ (armMach.getGpr s' (.reg d)) n (vr * imm) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ =>
            False) s := by
      intro r imm vr hr hrS
      dsimp only [armMulRegImmIns]
      by_cases hz : imm == 0#n
      · simp only [hz, ↓reduceIte]
        simpa [beq_iff_eq.mp hz] using armImmPool_wp hn64 d s (0#n)
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        by_cases hm1 : imm == ~~~0#n
        · simp only [hm1, ↓reduceIte, emitClean_cons, emitClean_nil]
          have himm : imm = ~~~0#n := beq_iff_eq.mp hm1
          have hmul : -vr = vr * ~~~0#n := by
            rw [show (~~~0#n) = (-1#n) from by
              rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> decide]
            simp [BitVec.mul_neg]
          refine armWrDst_of_eq hn64 d (armSubNegDir_wp (armWidthOf n) d r s) ?_ ?_
          · rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
              BitVec.setWidth_setWidth_of_le _ hnw, hr, himm]; exact hmul
          · intro hn32; subst hn32
            rw [show (armWidthOf 32).bits = 32 from rfl, hr, himm, hmul]
        · simp only [hm1, Bool.false_eq_true, ↓reduceIte]
          cases hp2 : armPow2Shift? imm with
          | some kshift =>
            have hfind : (List.range n).find? (fun k => imm == 1#n <<< k) = some kshift := hp2
            have hklt : kshift < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
            have himm : imm = 1#n <<< kshift :=
              beq_iff_eq.mp (find?_some_prop2 (fun k => imm == 1#n <<< k) hfind)
            have hmul : vr <<< kshift = vr * imm := by rw [himm, bv_mul_pow2 vr hklt]
            by_cases hk0 : kshift == 0
            · have hk0' : kshift = 0 := beq_iff_eq.mp hk0
              subst hk0'; simp only [beq_self_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
              have himm1 : imm = 1#n := by simpa using himm
              refine armWrDst_of_eq hn64 d (armMovRegDir_wp (armWidthOf n) d r s) ?_ ?_
              · rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw, hr,
                  himm1]
                simp
              · intro hn32; subst hn32
                rw [show (armWidthOf 32).bits = 32 from rfl, hr, himm1]; simp
            · simp only [hk0, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
              have hkltw : kshift < (armWidthOf n).bits := Nat.lt_of_lt_of_le hklt hnw
              have hshw :
                  (((s.regs.getXReg r).toBitVec.setWidth (armWidthOf n).bits <<< kshift).setWidth
                    64).setWidth n =
                    vr * imm := by
                rw [BitVec.setWidth_setWidth_of_le _ hn64, ← hmul]
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                simp [hi, Nat.lt_of_lt_of_le hi hnw, ← hr]
              refine armWrDst_of_eq hn64 d
                (armShiftImmDir_wp .shl (armWidthOf n) d r kshift hkltw s) hshw ?_
              intro hn32; subst hn32
              rw [show (armWidthOf 32).bits = 32 from rfl, hr, hmul]
          | none =>
            cases hp21 : armPow2Plus1Shift? imm with
            | some kshift =>
              have hfind : (List.range n).tail.find? (fun k => imm == (1#n <<< k) + 1#n)
                = some kshift := hp21
              have hklt : kshift < n := List.mem_range.mp (List.mem_of_mem_tail
                (List.mem_of_find?_eq_some hfind))
              have himm : imm = (1#n <<< kshift) + 1#n :=
                beq_iff_eq.mp (find?_some_prop2 (fun k => imm == (1#n <<< k) + 1#n) hfind)
              have hmul : vr + (vr <<< kshift) = vr * imm := by
                rw [himm, BitVec.mul_add, BitVec.mul_one, bv_mul_pow2 vr hklt, BitVec.add_comm]
              have hkltw : kshift < (armWidthOf n).bits := Nat.lt_of_lt_of_le hklt hnw
              simp only [emitClean_cons, emitClean_nil]
              refine armWrDst_of_eq hn64 d
                (armAddShiftLslDir_wp (armWidthOf n) d r r kshift hkltw s) ?_ ?_
              · rw [BitVec.setWidth_setWidth_of_le _ hn64, ← hmul]
                have haddw : ∀ (x y : BitVec (armWidthOf n).bits),
                    (x + y).setWidth n = x.setWidth n + y.setWidth n := fun x y => by
                  apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hnw)]
                rw [haddw, BitVec.setWidth_setWidth_of_le _ hnw, hr]
                congr 1
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                simp [hi, Nat.lt_of_lt_of_le hi hnw, ← hr]
              · intro hn32; subst hn32
                rw [show (armWidthOf 32).bits = 32 from rfl, hr, hmul]
            | none =>
              rw [emitClean_append, emitClean_cons, emitClean_nil]
              have ha : armArgInIns .X16 (.gpr (.reg r) : PArg Reg Empty ArmCond (.bits
                n)) = some ([], r) := rfl
              have hb : armArgInIns .X17 (.imm imm : PArg Reg Empty ArmCond (.bits n)) =
                  some (armMovImmI .X17 (imm.setWidth 64), .X17) := rfl
              have hpa' : armMach.PArgHolds s (.bits n) (.gpr (.reg r)) vr := ⟨hn64, hr⟩
              have hpb' : armMach.PArgHolds s (.bits n) (.imm imm) imm := rfl
              have hga' : ∀ r' ∈ (PArg.gpr (.reg r) : PArg Reg Empty ArmCond (.bits n)).gprs,
                r' ∉ armScratch := by
                simpa [PArg.gprs] using hrS
              refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa' hpb' hga' (by simp
                [PArg.gprs])) ?_
              rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
              refine armWrDst_after_scratch hn64 d (armBinDir_wp .mul (armWidthOf n) d r .X17
                s₂) hd₂ hfr₂ ?_ ?_
              · rw [BitVec.setWidth_setWidth_of_le _ hn64]
                have h1 := BitVec.setWidth_setWidth_of_le (s₂.regs.getXReg r).toBitVec
                  hnw |>.trans hra
                have h2 := BitVec.setWidth_setWidth_of_le (s₂.regs.getXReg .X17).toBitVec
                  hnw |>.trans hrb
                rw [← h1, ← h2]
                apply BitVec.eq_of_toNat_eq
                simp [armBinEval, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hnw)]
              · intro hn32; subst hn32
                rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb]; rfl
    cases k with
    | mul =>
      cases pa with
      | vec vr => exact vr.elim
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm _ => dsimp only at hc; exact hfbRun hc
        | gpr r => cases r with
          | SP => dsimp only at hc; simp [armArgInIns] at hc
          | reg rb =>
            dsimp only at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
            have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
            have hca : ca = va := hpa
            have hgb' : XRegOrSp.reg rb ∉ armScratch := hgb (.reg rb) (by simp [PArg.gprs])
            simpa [armBinEval, hca, BitVec.mul_comm] using armMulRegImm_wp rb ca hrb hgb'
      | gpr r => cases r with
        | SP => dsimp only at hc; simp [armArgInIns] at hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => dsimp only at hc; exact hfbRun hc
          | imm cb =>
            dsimp only at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
            have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            have hcb : cb = vb := hpb
            have hga' : XRegOrSp.reg ra ∉ armScratch := hga (.reg ra) (by simp [PArg.gprs])
            simpa [armBinEval, hcb] using armMulRegImm_wp ra cb hra hga'
    | and | or | xor =>
      cases pa with
      | vec vr => exact vr.elim
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm _ => dsimp only at hc; exact hfbRun hc
        | gpr r => cases r with
          | SP => dsimp only at hc; simp [armArgInIns] at hc
          | reg rb =>
            dsimp only at hc
            split at hc
            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨dir, hdir, rfl, rfl⟩
              exact logicImmStep true rb ca (armWidthOf n) (ca.setWidth 64)
                (by
                  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                    exact Or.inr (Or.inr rfl))
                (Or.inl rfl)
                (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
                (fun hn32 => by subst hn32; rw [BitVec.setWidth_setWidth_of_le _ (by decide),
                  BitVec.setWidth_eq])
                (congrArg some hdir) ⟨hpa, hpb⟩ rfl rfl
            · split at hc
              · next h816 =>
                have hn816 : n = 8 ∨ n = 16 := by
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h816; exact h816.1
                simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨dir, hdir, rfl, rfl⟩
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
                  (congrArg some hdir) ⟨hpa, hpb⟩ rfl rfl
              · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨⟨ca', ra⟩, ha, rfl, rfl⟩
                exact fallback (cb := []) (rb := rb) ha rfl (by simp) rfl
      | gpr r => cases r with
        | SP => dsimp only at hc; simp [armArgInIns] at hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => dsimp only at hc; exact hfbRun hc
          | imm cb =>
            dsimp only at hc
            split at hc
            · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨dir, hdir, rfl, rfl⟩
              exact logicImmStep false ra cb (armWidthOf n) (cb.setWidth 64)
                (by
                  first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                    exact Or.inr (Or.inr rfl))
                (Or.inl rfl)
                (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
                (fun hn32 => by subst hn32; rw [BitVec.setWidth_setWidth_of_le _ (by decide),
                  BitVec.setWidth_eq])
                (congrArg some hdir) ⟨hpa, hpb⟩ rfl rfl
            · split at hc
              · next h816 =>
                have hn816 : n = 8 ∨ n = 16 := by
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h816; exact h816.1
                simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨dir, hdir, rfl, rfl⟩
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
                  (congrArg some hdir) ⟨hpa, hpb⟩ rfl rfl
              · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨⟨cb', rb⟩, hb, rfl, rfl⟩
                exact fallback (ca := []) (ra := ra) rfl hb rfl rfl
    | add =>
      cases pa with
      | vec vr => exact vr.elim
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm _ => dsimp only at hc; exact hfbRun hc
        | gpr r => cases r with
          | SP => dsimp only at hc; simp [armArgInIns] at hc
          | reg rb =>
            dsimp only at hc
            rcases option_none_or_some (armAddSubImmI? false (armWidthOf n) d rb ca) with
              hnone | ⟨dir, hdir⟩
            · simp only [hnone, bind, Option.bind_eq_some_iff, Option.some.injEq,
                Prod.mk.injEq] at hc
              rcases hc with ⟨⟨ca', ra⟩, ha, rfl, rfl⟩
              exact fallback (cb := []) (rb := rb) ha rfl (by simp) rfl
            · simp only [hdir, Option.some.injEq, Prod.mk.injEq] at hc
              exact addSubImmStep false true (Or.inl rfl) rb ca hdir rfl ⟨hpa, hpb⟩
                hc.1.symm hc.2.symm
      | gpr r => cases r with
        | SP => dsimp only at hc; simp [armArgInIns] at hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => dsimp only at hc; exact hfbRun hc
          | imm cb =>
            dsimp only at hc
            rcases option_none_or_some (armAddSubImmI? false (armWidthOf n) d ra cb) with
              hnone | ⟨dir, hdir⟩
            · simp only [hnone, bind, Option.bind_eq_some_iff, Option.some.injEq,
                Prod.mk.injEq] at hc
              rcases hc with ⟨⟨cb', rb⟩, hb, rfl, rfl⟩
              exact fallback (ca := []) (ra := ra) rfl hb rfl rfl
            · simp only [hdir, Option.some.injEq, Prod.mk.injEq] at hc
              exact addSubImmStep false false (Or.inl rfl) ra cb hdir rfl ⟨hpa, hpb⟩
                hc.1.symm hc.2.symm
    | sub =>
      cases pa with
      | vec vr => exact vr.elim
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm _ => dsimp only at hc; exact hfbRun hc
        | gpr r => cases r with
          | SP => dsimp only at hc; simp [armArgInIns] at hc
          | reg rb =>
            dsimp only at hc
            by_cases hca0 : ca == 0#n
            · simp only [hca0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl⟩
              simp only [emitClean_cons, emitClean_nil]
              have hva0 : va = 0#n := by
                have hc0 : ca = 0#n := beq_iff_eq.mp hca0
                have hpa' : va = ca := hpa.symm
                exact hpa'.trans hc0
              have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
                simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
              refine armWrDst_of_eq hn64 d (armSubNegDir_wp (armWidthOf n) d rb s) ?_ ?_
              · rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
                  BitVec.setWidth_setWidth_of_le _ hnw, hrb]
                simp [armBinEval, hva0]
              · intro hn32; subst hn32
                have hw32 : (armWidthOf 32).bits = 32 := rfl
                rw [hw32, hrb]; simp [armBinEval, hva0]
            · simp only [hca0, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hcan1 : ca == ~~~0#n
              · simp only [hcan1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨rfl, rfl⟩
                simp only [emitClean_cons, emitClean_nil]
                have hvan1 : va = ~~~0#n := hpa.symm.trans (beq_iff_eq.mp hcan1)
                have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
                  simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
                refine armWrDst_of_eq hn64 d (armOrnNotDir_wp (armWidthOf n) d rb s) ?_ ?_
                · rw [BitVec.setWidth_setWidth_of_le _ hn64]
                  dsimp only [armBinEval]
                  rw [hvan1, bv_not0_sub_eq_not]
                  apply BitVec.eq_of_getLsbD_eq; intro i hi
                  rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;>
                    simp [hi, armWidthOf, ← hrb]
                · intro hn32; subst hn32
                  rw [show (armWidthOf 32).bits = 32 from rfl, hrb]
                  dsimp only [armBinEval]
                  rw [hvan1, bv_not0_sub_eq_not]
              · simp only [hcan1, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff,
                  Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨⟨ca', ra⟩, ha, rfl, rfl⟩
                exact fallback (cb := []) (rb := rb) ha rfl (by simp) rfl
      | gpr r => cases r with
        | SP => dsimp only at hc; simp [armArgInIns] at hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => dsimp only at hc; exact hfbRun hc
          | imm cb =>
            dsimp only at hc
            rcases option_none_or_some (armAddSubImmI? true (armWidthOf n) d ra cb) with
              hnone | ⟨dir, hdir⟩
            · simp only [hnone, bind, Option.bind_eq_some_iff, Option.some.injEq,
                Prod.mk.injEq] at hc
              rcases hc with ⟨⟨cb', rb⟩, hb, rfl, rfl⟩
              exact fallback (ca := []) (ra := ra) rfl hb rfl rfl
            · simp only [hdir, Option.some.injEq, Prod.mk.injEq] at hc
              exact addSubImmStep true false (Or.inr rfl) ra cb hdir rfl ⟨hpa, hpb⟩
                hc.1.symm hc.2.symm

theorem armNegOp_wp [Host] {n : Nat} (pa : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : (if ![8, 16, 32, 64].contains n then none
      else match pa with
        | .imm cv => some (armMovImmI d ((-cv).setWidth 64), maskNone)
        | .gpr (.reg r) =>
          some ([armIselInsI (.SUB_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh r))],
            maskNone)
        | .gpr .SP => none) = some (c, clob))
    (hp : armMach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (-va) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  split at hc
  · simp at hc
  · rename_i hn; replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    have hnw := mem_armWidths_le_armWidth hn
    cases pa with
    | vec vr => exact vr.elim
    | imm cv =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      simp only [Machine.PArgHolds] at hp; subst hp
      exact armImmPool_wp hn64 d s (-cv)
    | gpr r => cases r with
      | SP => simp at hc
      | reg rx =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hp.2
        exact armWrDst_of_eq hn64 d (armSubNegDir_wp (armWidthOf n) d rx s)
          (by rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
            BitVec.setWidth_setWidth_of_le _ hnw, hra])
          (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hra])

theorem armNotOp_wp [Host] {n : Nat} (pa : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : (if ![8, 16, 32, 64].contains n then none
      else match pa with
        | .imm cv => some (armMovImmI d ((~~~cv).setWidth 64), maskNone)
        | .gpr (.reg r) =>
          some ([armIselInsI (.ORN_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh r))],
            maskNone)
        | .gpr .SP => none) = some (c, clob))
    (hp : armMach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (~~~va) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  split at hc
  · simp at hc
  · rename_i hn; replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    cases pa with
    | vec vr => exact vr.elim
    | imm cv =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      simp only [Machine.PArgHolds] at hp; subst hp
      exact armImmPool_wp hn64 d s (~~~cv)
    | gpr r => cases r with
      | SP => simp at hc
      | reg rx =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hp.2
        exact armWrDst_of_eq hn64 d (armOrnNotDir_wp (armWidthOf n) d rx s)
          (by apply BitVec.eq_of_getLsbD_eq; intro i hi
              rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp [hi, armWidthOf, ← hra])
          (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hra])

/-! ## 3. Shifts (`armShiftOp`) and rotates (`armRotOp`) -/

@[expose]
def armShiftEval (k : ArmShiftK) {m : Nat} (a b : BitVec m) : BitVec m :=
  match k with
  | .shl => a <<< (b.toNat % m)
  | .lshr => a >>> (b.toNat % m)
  | .ashr => a.sshiftRight (b.toNat % m)

private theorem armShiftDir_wp [Host] (k : ArmShiftK) (w : RegWidth) (d ra rb : XReg)
  (s : MachineData) :
    _root_.Program.wp [match k with
      | .shl => ins (.LSLV (zr d w) (zr ra w) (zr rb w))
      | .lshr => ins (.LSRV (zr d w) (zr ra w) (zr rb w))
      | .ashr => ins (.ASRV (zr d w) (zr ra w) (zr rb w))]
      (fun s' => s' = wr s d ((armShiftEval k
        ((s.regs.getXReg ra).toBitVec.setWidth w.bits)
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64))
      (fun _ _ => False) s := by
  cases k <;> cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, BitVec.ushiftRight_eq, RegWidth.bits, MemWidth.bits,
        BitVec.setWidth_eq]
      exact hk _ rfl

private theorem armAndiMask32_wp [Host] {n : Nat} (hn : n = 8 ∨ n = 16) (src : XReg) (s :
  MachineData) :
    _root_.Program.wp [ins (.AND_i (.low (.reg .X17) .W32) (zr src .W32) (armShiftMaskConst n))]
      (fun s' => s' = wr s .X17 (((s.regs.getXReg src).toBitVec.setWidth 32 &&& BitVec.ofNat 32 (n
        - 1)).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    have hmask : (BitVec.ofInt 32 (Int64.ofNat (n - 1)).toInt) = BitVec.ofNat 32 (n - 1) := by
      rcases hn with rfl | rfl <;> decide
    simp only [t_step_simp, ConstExpr.interp, armShiftMaskConst, hmask]; exact hk _ rfl

private theorem armAndiMask32_eq {n : Nat} (hn : n = 8 ∨ n = 16) {x : BitVec 32} {v : BitVec n}
    (hx : x.setWidth n = v) :
    x &&& BitVec.ofNat 32 (n - 1) = v.setWidth 32 &&& BitVec.ofNat 32 (n - 1) := by
  have hnw : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
  by_cases hin : i < n
  · have hxi := congrArg (fun z => z.getLsbD i) hx
    simp [hin, show i < 32 by omega] at hxi ⊢
    rw [hxi]
  · simp [getLsbD_shiftMask_ge hn hin]

theorem armShiftOp_wp [Host] (k : ArmShiftK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armShiftOpIns k n pa pb d = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armShiftEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only [armShiftOpIns] at hc; split at hc
  · simp at hc
  · rename_i hn; replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    split at hc
    · rename_i hn3264
      have hn' : n = 32 ∨ n = 64 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hn3264
        exact hn3264
      have varFallback : ∀ {ca ra cb rb},
          armArgInIns .X16 pa = some (ca, ra) → armArgInIns .X17 pb = some (cb, rb) →
          c = ca ++ cb ++ [match k with
            | .shl =>
              armIselInsI (.LSLV (zr d (armWidthOf n))
                (zr ra (armWidthOf n)) (zr rb (armWidthOf n)))
            | .lshr =>
              armIselInsI (.LSRV (zr d (armWidthOf n))
                (zr ra (armWidthOf n)) (zr rb (armWidthOf n)))
            | .ashr =>
              armIselInsI (.ASRV (zr d (armWidthOf n))
                (zr ra (armWidthOf n)) (zr rb (armWidthOf n)))] →
          clob = maskNone →
          _root_.Program.wp (emitClean c) (fun s' =>
            GprHoldsZ (armMach.getGpr s' (.reg d)) n (armShiftEval k va vb) ∧
            armMach.mem s' = armMach.mem s ∧ armMach.Frame armCondReads s s' (.reg d :: armScratch)
              [] clob)
            (fun _ _ => False) s := by
        intro ca ra cb rb ha hb hceq hclob; subst hceq; subst hclob
        rw [emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
        rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
        cases k <;>
          first
          | refine armWrDst_after_scratch hn64 d
              (armShiftDir_wp .shl (armWidthOf n) d ra rb s₂) hd₂ hfr₂ ?_ ?_
          | refine armWrDst_after_scratch hn64 d
              (armShiftDir_wp .lshr (armWidthOf n) d ra rb s₂) hd₂ hfr₂ ?_ ?_
          | refine armWrDst_after_scratch hn64 d
              (armShiftDir_wp .ashr (armWidthOf n) d ra rb s₂) hd₂ hfr₂ ?_ ?_
        all_goals
          first
          | (rcases hn' with rfl | rfl
             · rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb,
                 BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]
             · rw [show (armWidthOf 64).bits = 64 from rfl, hra, hrb,
                 BitVec.setWidth_eq, BitVec.setWidth_eq])
          | (intro hn32; subst hn32
             rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb])
      cases pa with
      | vec vr => exact vr.elim
      | imm _ =>
        simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, rfl, rfl⟩; exact varFallback ha hb rfl rfl
      | gpr r => cases r with
        | SP => simp [armArgInIns] at hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ =>
            simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨⟨ca, ra'⟩, ha, ⟨cb, rb'⟩, hb, rfl, rfl⟩; exact varFallback ha hb rfl rfl
          | imm cb =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
            have hcb : cb = vb := hpb
            have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            rcases hn' with rfl | rfl
            · cases k <;>
                first
                | refine armWrDst_of_eq hn64 d (armShiftImmDir_wp .shl .W32 d ra
                    (cb.toNat % 32) (Nat.mod_lt _ (by decide)) s) ?_ ?_
                | refine armWrDst_of_eq hn64 d (armShiftImmDir_wp .lshr .W32 d ra
                    (cb.toNat % 32) (Nat.mod_lt _ (by decide)) s) ?_ ?_
                | refine armWrDst_of_eq hn64 d (armShiftImmDir_wp .ashr .W32 d ra
                    (cb.toNat % 32) (Nat.mod_lt _ (by decide)) s) ?_ ?_
              all_goals
                first
                | (simp only [RegWidth.bits, MemWidth.bits]
                   rw [hra, hcb, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]; rfl)
                | (intro _; simp only [RegWidth.bits, MemWidth.bits]
                   rw [hra, hcb]; rfl)
            · cases k <;>
                first
                | refine armWrDst_of_eq hn64 d (armShiftImmDir_wp .shl .W64 d ra
                    (cb.toNat % 64) (Nat.mod_lt _ (by decide)) s) ?_ (fun h => by cases h)
                | refine armWrDst_of_eq hn64 d (armShiftImmDir_wp .lshr .W64 d ra
                    (cb.toNat % 64) (Nat.mod_lt _ (by decide)) s) ?_ (fun h => by cases h)
                | refine armWrDst_of_eq hn64 d (armShiftImmDir_wp .ashr .W64 d ra
                    (cb.toNat % 64) (Nat.mod_lt _ (by decide)) s) ?_ (fun h => by cases h)
              all_goals
                simp only [RegWidth.bits, MemWidth.bits]
                rw [hra, hcb, BitVec.setWidth_eq, BitVec.setWidth_eq]
                rfl
    · rename_i hn816
      have hn' : n = 8 ∨ n = 16 := by rcases mem_armWidths hn with rfl | rfl | rfl | rfl
        <;> simp at hn816 ⊢
      have hn32 : n ≠ 32 := by rcases hn' with rfl | rfl <;> decide
      have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
      have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, rfl, rfl⟩
      simp only [List.append_assoc]; rw [← List.append_assoc ca cb, emitClean_append]
      refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
      rintro s₂ ⟨hra, hrb, hneA, hneB, hd₂, _, hfr₂⟩
      cases k <;> dsimp only <;> simp only [emitClean_append, emitClean_cons, emitClean_nil]
      · refine armScratch_cons x17_mem_scratch hd₂ hfr₂ (armAndiMask32_wp hn' rb s₂) fun s₃ hs₃ hd₃
          hfr₃ => ?_
        refine armWrDst_after_scratch hn64 d (armShiftDir_wp .shl .W32 d ra .X17 s₃) hd₃ hfr₃ ?_
          (fun h => absurd h hn32)
        have h17 : (s₃.regs.getXReg .X17).toBitVec.setWidth 32 = vb.setWidth 32 &&& BitVec.ofNat
          32 (n - 1) := by
          rw [hs₃]; simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
          exact armAndiMask32_eq hn' (by rwa [BitVec.setWidth_setWidth_of_le _ hnw32])
        have hra3 : (s₃.regs.getXReg ra).toBitVec.setWidth n = va := by
          rw [hs₃, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneA.symm]; exact hra
        simp only [armShiftEval, RegWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64, h17]
        have hres := shl_subword_mask hn' ((s₃.regs.getXReg ra).toBitVec.setWidth 32) vb
        rw [BitVec.setWidth_setWidth_of_le _ hnw32, hra3] at hres
        rw [← BitVec.setWidth_setWidth_of_le _ hnw32]; exact hres
      · refine armScratch_cons x16_mem_scratch hd₂ hfr₂ (armExt32_wp false hn0 hnw32 .X16 ra s₂
          va hra) fun s₃ hs₃ hd₃ hfr₃ => ?_
        refine armScratch_cons x17_mem_scratch hd₃ hfr₃ (armAndiMask32_wp hn' rb s₃) fun s₄ hs₄ hd₄
          hfr₄ => ?_
        refine armWrDst_after_scratch hn64 d (armShiftDir_wp .lshr .W32 d .X16 .X17 s₄) hd₄ hfr₄ ?_
          (fun h => absurd h hn32)
        have h17 : (s₄.regs.getXReg .X17).toBitVec.setWidth 32 = vb.setWidth 32 &&& BitVec.ofNat
          32 (n - 1) := by
          rw [hs₄]; simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
          exact armAndiMask32_eq hn' (by
            rw [hs₃, BitVec.setWidth_setWidth_of_le _ hnw32,
              Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneB.symm, hrb])
        have h16 : (s₄.regs.getXReg .X16).toBitVec.setWidth 32 = va.setWidth 32 := by
          rw [hs₄, Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide), hs₃]
          simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
        simp only [armShiftEval, RegWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64, h17, h16]
        rw [← BitVec.setWidth_setWidth_of_le _ hnw32]; exact lshr_subword_mask hn' va vb
      · refine armScratch_cons x16_mem_scratch hd₂ hfr₂ (armExt32_wp true hn0 hnw32 .X16 ra s₂
          va hra) fun s₃ hs₃ hd₃ hfr₃ => ?_
        refine armScratch_cons x17_mem_scratch hd₃ hfr₃ (armAndiMask32_wp hn' rb s₃) fun s₄ hs₄ hd₄
          hfr₄ => ?_
        refine armWrDst_after_scratch hn64 d (armShiftDir_wp .ashr .W32 d .X16 .X17 s₄) hd₄ hfr₄ ?_
          (fun h => absurd h hn32)
        have h17 : (s₄.regs.getXReg .X17).toBitVec.setWidth 32 = vb.setWidth 32 &&& BitVec.ofNat
          32 (n - 1) := by
          rw [hs₄]; simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
          exact armAndiMask32_eq hn' (by
            rw [hs₃, BitVec.setWidth_setWidth_of_le _ hnw32,
              Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneB.symm, hrb])
        have h16 : (s₄.regs.getXReg .X16).toBitVec.setWidth 32 = va.signExtend 32 := by
          rw [hs₄, Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide), hs₃]
          simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
        simp only [armShiftEval, RegWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64, h17, h16]
        rw [← BitVec.setWidth_setWidth_of_le _ hnw32]; exact ashr_subword_mask hn' va vb

private theorem armRorvDir_wp [Host] (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    _root_.Program.wp [ins (.RORV (zr d w) (zr ra w) (zr rb w))]
      (fun s' => s' = wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits).rotateRight
        (((s.regs.getXReg rb).toBitVec.setWidth w.bits).toNat % w.bits)).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases w <;> (
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      exact hk _ rfl)

private theorem armExtrDir_wp [Host] (w : RegWidth) (d ra : XReg) (k : Nat) (s : MachineData) :
    _root_.Program.wp [ins (.EXTR (zr d w) (zr ra w) (zr ra w) k)]
      (fun s' => s' = wr s d ((((s.regs.getXReg ra).toBitVec.setWidth
        w.bits).rotateRight k).setWidth 64))
      (fun _ _ => False) s := by
  cases w <;> exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
    simp only [t_step_simp]; rw [evalEXTR_rotr]
    simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl

theorem armRotOp_wp [Host] (isLeft : Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armRotOpIns isLeft n pa pb d = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n
        (if isLeft then va.rotateLeft (vb.toNat % n) else va.rotateRight (vb.toNat % n)) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only [armRotOpIns] at hc; split at hc
  · simp at hc
  · rename_i hn; replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    split at hc
    · rename_i hn3264
      have hn' : n = 32 ∨ n = 64 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hn3264
        exact hn3264
      have hrot_mod : ∀ {x : BitVec n} (m : Nat), x.rotateRight (m % n) = x.rotateRight m :=
        fun {x} m => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; rcases hn' with rfl | rfl <;> simp [hi]
      have hrot_neg : ∀ {x y : BitVec n},
        x.rotateRight ((-y).toNat % n) = x.rotateLeft (y.toNat % n) := fun {x y} => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rcases hn' with rfl | rfl <;> simp [hi] <;> grind
      have hrot_sub : ∀ {x y : BitVec n},
        x.rotateRight ((n - y.toNat % n) % n) = x.rotateLeft (y.toNat % n) := fun {x y} => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rcases hn' with rfl | rfl <;> simp [hi] <;> grind
      have varFallback : ∀ {ca ra cb rb},
          armArgInIns .X16 pa = some (ca, ra) → armArgInIns .X17 pb = some (cb, rb) →
          c = ca ++ cb ++ (if isLeft then
            [armIselInsI (.SUB_s (zr .X17 (armWidthOf n)) (xzr (armWidthOf n)) (sh rb)),
             armIselInsI (.RORV (zr d (armWidthOf n))
               (zr ra (armWidthOf n)) (zr .X17 (armWidthOf n)))]
            else [armIselInsI (.RORV (zr d (armWidthOf n))
              (zr ra (armWidthOf n)) (zr rb (armWidthOf n)))]) →
          clob = maskNone →
          _root_.Program.wp (emitClean c) (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n
              (if isLeft then va.rotateLeft (vb.toNat % n) else va.rotateRight (vb.toNat % n)) ∧
            armMach.mem s' = armMach.mem s ∧ armMach.Frame armCondReads s s' (.reg d :: armScratch)
              [] clob)
            (fun _ _ => False) s := by
        intro ca ra cb rb ha hb hceq hclob; subst hceq; subst hclob
        rw [emitClean_append]
        refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
        rintro s₂ ⟨hra, hrb, hneA, _, hd₂, _, hfr₂⟩
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
        · refine armWrDst_after_scratch hn64 d
            (armRorvDir_wp (armWidthOf n) d ra rb s₂) hd₂ hfr₂ ?_ ?_
          · rcases hn' with rfl | rfl
            · rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb,
                BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]
            · rw [show (armWidthOf 64).bits = 64 from rfl, hra, hrb,
                BitVec.setWidth_eq, BitVec.setWidth_eq]
          · intro hn32; subst hn32
            rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb]
        · refine armScratch_cons x17_mem_scratch hd₂ hfr₂ (armSubNegDir_wp (armWidthOf
            n) .X17 rb s₂) fun s₃ hs₃ hd₃ hfr₃ => ?_
          refine armWrDst_after_scratch hn64 d
            (armRorvDir_wp (armWidthOf n) d ra .X17 s₃) hd₃ hfr₃ ?_ ?_
          · rcases hn' with rfl | rfl
            · rw [hs₃, show (armWidthOf 32).bits = 32 from rfl]
              simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
                Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneA.symm,
                BitVec.setWidth_setWidth_of_le _ hn64]
              rw [hra, hrb, BitVec.setWidth_eq, BitVec.setWidth_eq, hrot_neg]
            · rw [hs₃, show (armWidthOf 64).bits = 64 from rfl]
              simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
                Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneA.symm,
                BitVec.setWidth_setWidth_of_le _ hn64]
              rw [hra, hrb, BitVec.setWidth_eq, BitVec.setWidth_eq, hrot_neg]
          · intro hn32; subst hn32
            rw [hs₃, show (armWidthOf 32).bits = 32 from rfl]
            simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
              Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneA.symm, BitVec.setWidth_setWidth_of_le _ hn64]
            rw [hra, hrb, BitVec.setWidth_eq, hrot_neg]
      cases pa with
      | vec vr => exact vr.elim
      | imm _ =>
        simp only [bind, Option.bind_eq_some_iff] at hc
        rcases hc with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, htail⟩
        cases isLeft <;> simp only [↓reduceIte, Bool.false_eq_true, Option.some.injEq,
          Prod.mk.injEq] at htail <;>
          rcases htail with ⟨rfl, rfl⟩ <;> exact varFallback ha hb rfl rfl
      | gpr r => cases r with
        | SP => simp [armArgInIns] at hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ =>
            simp only [bind, Option.bind_eq_some_iff] at hc
            rcases hc with ⟨⟨ca, ra'⟩, ha, ⟨cb, rb'⟩, hb, htail⟩
            cases isLeft <;> simp only [↓reduceIte, Bool.false_eq_true, Option.some.injEq,
              Prod.mk.injEq] at htail <;>
              rcases htail with ⟨rfl, rfl⟩ <;> exact varFallback ha hb rfl rfl
          | imm cb =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
            have hcb : cb = vb := hpb
            have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            rcases hn' with rfl | rfl
            · cases isLeft
              · refine armWrDst_of_eq hn64 d (armExtrDir_wp .W32 d ra _ s) ?_ ?_
                · simp only [RegWidth.bits, MemWidth.bits, hcb, Bool.false_eq_true, ↓reduceIte]
                  rw [hra, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, hrot_mod]
                · intro _
                  simp only [RegWidth.bits, MemWidth.bits, hcb, Bool.false_eq_true, ↓reduceIte]
                  rw [hra, hrot_mod]
              · refine armWrDst_of_eq hn64 d (armExtrDir_wp .W32 d ra _ s) ?_ ?_
                · simp only [RegWidth.bits, MemWidth.bits, hcb, ↓reduceIte]
                  rw [hra, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]
                  exact hrot_sub
                · intro _
                  simp only [RegWidth.bits, MemWidth.bits, hcb, ↓reduceIte]
                  rw [hra, hrot_sub]
            · cases isLeft
              · refine armWrDst_of_eq hn64 d (armExtrDir_wp .W64 d ra _ s) ?_ (fun h => by cases h)
                simp only [RegWidth.bits, MemWidth.bits, hcb, Bool.false_eq_true, ↓reduceIte]
                rw [hra, BitVec.setWidth_eq, BitVec.setWidth_eq, hrot_mod]
              · refine armWrDst_of_eq hn64 d (armExtrDir_wp .W64 d ra _ s) ?_ (fun h => by cases h)
                simp only [RegWidth.bits, MemWidth.bits, hcb, ↓reduceIte]
                rw [hra, BitVec.setWidth_eq, BitVec.setWidth_eq]; exact hrot_sub
    · rename_i hn816
      have hn' : n = 8 ∨ n = 16 := by rcases mem_armWidths hn with rfl | rfl | rfl | rfl
        <;> simp at hn816 ⊢
      have hn32 : n ≠ 32 := by rcases hn' with rfl | rfl <;> decide
      have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
      have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, rfl, rfl⟩
      simp only [List.append_assoc]; rw [← List.append_assoc ca cb, emitClean_append]
      refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
      rintro s₂ ⟨hra, hrb, _, hneB, hd₂, _, hfr₂⟩
      simp only [emitClean_append, emitClean_cons, emitClean_nil, emitClean_ite]
      refine armScratch_cons x16_mem_scratch hd₂ hfr₂ (armExt32_wp false hn0 hnw32 .X16 ra s₂
        va hra) fun s₂' hs₂' hd₂' hfr₂' => ?_
      refine armScratch_cons x16_mem_scratch hd₂' hfr₂'
        (show _root_.Program.wp
            [ins (.ORR_s (zr .X16 .W32) (zr .X16 .W32)
              { reg := zr .X16 .W32, amount := Int64.ofNat n, shift := .LSL })]
            (fun s' => s' = wr s₂' .X16 (BitVec.setWidth 64 (va.setWidth 32 ||| va.setWidth
              32 <<< n)))
            (fun _ _ => False) s₂' from armDirFallsTo_wp fun {_} p next jmp Q hk => by
          simp only [t_step_simp, hs₂', Reg64s.getXReg_setXReg_same, RegWidth.bits, MemWidth.bits,
            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
            Bool.false_eq_true, ↓reduceIte, Int64.toInt_ofNat_of_lt (by omega : n < 2 ^ 63),
            Int.toNat_natCast]
          exact hk _ (by rw [hs₂']; rfl)) fun s₃ hs₃ hd₃ hfr₃ => ?_
      have h16₃ : (s₃.regs.getXReg .X16).toBitVec.setWidth 32 = (va.setWidth 32 ||| (va.setWidth
        32 <<< n)) := by
        rw [hs₃]; simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      have hrb₃ : (s₃.regs.getXReg rb).toBitVec.setWidth n = vb := by
        rw [hs₃, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneB.symm, hs₂',
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneB.symm]; exact hrb
      cases isLeft
      · refine armScratch_cons x17_mem_scratch hd₃ hfr₃ (armAndiMask32_wp hn' rb s₃) fun s₄ hs₄ hd₄
          hfr₄ => ?_
        refine armWrDst_after_scratch hn64 d (armShiftDir_wp .lshr .W32 d .X16 .X17 s₄) hd₄ hfr₄ ?_
          (fun h => absurd h hn32)
        have h17 : (s₄.regs.getXReg .X17).toBitVec.setWidth 32 = vb.setWidth 32 &&& BitVec.ofNat
          32 (n - 1) := by
          rw [hs₄]; simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
          exact armAndiMask32_eq hn' (by rwa [BitVec.setWidth_setWidth_of_le _ hnw32])
        have h16 : (s₄.regs.getXReg .X16).toBitVec.setWidth 32 = (va.setWidth 32 ||| (va.setWidth
          32 <<< n)) := by
          rw [hs₄, Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide)]; exact h16₃
        simp only [armShiftEval, RegWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64, h17, h16]
        rw [← BitVec.setWidth_setWidth_of_le _ hnw32]; exact rotr_subword_mask hn' va vb
      · refine armScratch_cons x17_mem_scratch hd₃ hfr₃ (armSubNegDir_wp
          .W32 .X17 rb s₃) fun s₃' hs₃' hd₃' hfr₃' => ?_
        refine armScratch_cons x17_mem_scratch hd₃' hfr₃' (armAndiMask32_wp hn' .X17
          s₃') fun s₄ hs₄ hd₄ hfr₄ => ?_
        refine armWrDst_after_scratch hn64 d (armShiftDir_wp .lshr .W32 d .X16 .X17 s₄) hd₄ hfr₄ ?_
          (fun h => absurd h hn32)
        have h17 : (s₄.regs.getXReg .X17).toBitVec.setWidth 32 = (0#32 - vb.setWidth 32)
          &&& BitVec.ofNat 32 (n - 1) := by
          rw [hs₄]; simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
          have hsub : (0#32 - vb.setWidth 32).setWidth n = -vb := by
            rw [BitVec.zero_sub, setWidth_neg_of_le hnw32, BitVec.setWidth_setWidth_of_le _ hnw32,
              BitVec.setWidth_eq]
          have h17' : ((s₃'.regs.getXReg .X17).toBitVec.setWidth 32).setWidth n = -vb := by
            rw [hs₃', Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, RegWidth.bits,
              BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
                BitVec.setWidth_setWidth_of_le _ hnw32,
              setWidth_neg_of_le hnw32, BitVec.setWidth_setWidth_of_le _ hnw32, hrb₃]
          rw [armAndiMask32_eq hn' h17', ← armAndiMask32_eq hn' hsub]
        have h16 : (s₄.regs.getXReg .X16).toBitVec.setWidth 32 = (va.setWidth 32 ||| (va.setWidth
          32 <<< n)) := by
          rw [hs₄, Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide), hs₃',
            Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide)]; exact h16₃
        simp only [armShiftEval, RegWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64, h17, h16]
        rw [← BitVec.setWidth_setWidth_of_le _ hnw32]; exact rotl_subword_mask hn' va vb

end LeanQbe.T.Arm64
