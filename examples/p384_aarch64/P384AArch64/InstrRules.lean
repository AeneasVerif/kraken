import P384AArch64.FragTactics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 512

open Std.ExtHashMap
open Kraken (WellFormedLayout Labels)
open Kraken.AArch64
open Kraken.AArch64.Stack
open P384.FragTactics

namespace P384.InstrRules

theorem bv64_ofInt_signed_add (base : BitVec 64) (off : Int64) :
    BitVec.ofInt 64 (base.signed + off.toInt) = base + off.toBitVec := by
  apply BitVec.eq_of_toInt_eq
  change (BitVec.ofInt 64 (base.toInt + off.toBitVec.toInt)).toInt = (base + off.toBitVec).toInt
  simp [BitVec.toInt_ofInt, BitVec.toInt_add]

theorem bv64_ofInt_signed (base : BitVec 64) :
    BitVec.ofInt 64 base.signed = base := by
  simpa [BitVec.signed] using (BitVec.ofInt_toInt (x := base))

theorem bv64_ofInt_int64 (i : Int64) :
    BitVec.ofInt 64 i.toInt = i.toBitVec := by
  change BitVec.ofInt 64 i.toBitVec.toInt = i.toBitVec
  exact BitVec.ofInt_toInt

theorem sp_align_cond_false {sp : BitVec 64} (h : sp.toNat % 16 = 0) :
    (sp % 16#64 != 0#64) = false := by
  simp only [bne_eq_false_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_umod, h]

theorem aligned16_sub {sp : BitVec 64} {n : Nat} (h : sp.toNat % 16 = 0) (hn : n % 16 = 0) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem aligned16_add {sp : BitVec 64} {n : Nat} (h : sp.toNat % 16 = 0) (hn : n % 16 = 0) :
    (sp + BitVec.ofNat 64 n).toNat % 16 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem getRegOrSp_w64 (regs : Reg64s) (r : XRegOrSp) :
    regs.getRegOrSp (.low r .W64) = regs.getRegOrSp64 r := by
  simp [Reg64s.getRegOrSp, RegOrSp.base, BitVec.take, RegWidth.bits]

private theorem getRegOrZr_w64 (regs : Reg64s) (r : XRegOrXzr) :
    regs.getRegOrZr (.low r .W64) = regs.getRegOrZr64 r := by
  simp [Reg64s.getRegOrZr, RegOrZr.base, BitVec.take, RegWidth.bits]

private theorem getRegOrSp_w32 (regs : Reg64s) (r : XRegOrSp) :
    regs.getRegOrSp (.low r .W32) = (regs.getRegOrSp64 r).take 32 := by
  simp [Reg64s.getRegOrSp, RegOrSp.base, RegWidth.bits]

private theorem getRegOrZr_w32 (regs : Reg64s) (r : XRegOrXzr) :
    regs.getRegOrZr (.low r .W32) = (regs.getRegOrZr64 r).take 32 := by
  simp [Reg64s.getRegOrZr, RegOrZr.base, RegWidth.bits]

private theorem store64_word_ec {s : MachineData} {addr old v : BitVec 64} {R : DataMem → Prop}
    {ret : MachineData → Effects} {post : MachineState → Prop}
    (hmem : s.dmem =⋆ Word64At addr old ⋆ R)
    (hk : (Mem.storeInt s.dmem addr 8 v.toInt =⋆ Word64At addr v ⋆ R) →
      (ret { s with dmem := Mem.storeInt s.dmem addr 8 v.toInt }).All post) :
    (s.store addr v ret).All post :=
  store64_word hmem (hk (storeInt_word hmem))

theorem step_label {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {l : Label}
    (hd : prog[k]? = some (.label l))
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ :=
  step_at hd hk

/-! ### Load / Store (register base, SP base, pre/post-indexed) -/

theorem step_ldr_reg {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst base : XReg} {off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .LDR (.low (.reg dst) .W64)
      (.addr ⟨.low (.reg base) .W64, .imm ⟨.int64 off, none⟩⟩)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hmem : dm =⋆ Word64At ((r.getXReg base).toBitVec + off.toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setXReg dst val, vr, sf, dm⟩, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
    AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, bv64_ofInt_signed_add]
  exact load64_word hmem (by
    simpa only [MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Kraken.Effects.All] using hk)

theorem step_ldr_sp {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : XReg} {off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .LDR (.low (.reg dst) .W64)
      (.addr ⟨.low .SP .W64, .imm ⟨.int64 off, none⟩⟩)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hsp : r.SP.toBitVec.toNat % 16 = 0)
    (hmem : dm =⋆ Word64At (r.SP.toBitVec + off.toBitVec) val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setXReg dst val, vr, sf, dm⟩, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
    AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, sp_align_cond_false hsp,
    Bool.false_eq_true, ↓reduceIte, bv64_ofInt_signed_add]
  exact load64_word hmem (by
    simpa only [MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Kraken.Effects.All] using hk)

theorem step_ldr_sp_post {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : XReg} {off : Int64} {val : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .LDR (.low (.reg dst) .W64)
      (.addr ⟨.low .SP .W64, .imm ⟨.int64 off, some .Post⟩⟩)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hsp : r.SP.toBitVec.toNat % 16 = 0)
    (hmem : dm =⋆ Word64At r.SP.toBitVec val ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨(r.setRegOrSp64 .SP (r.SP.toBitVec + off.toBitVec)).setXReg dst val, vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
    AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!,
    Reg64s.setRegOrSp, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, sp_align_cond_false hsp,
    Bool.false_eq_true, ↓reduceIte, bv64_ofInt_signed, bv64_ofInt_signed_add]
  exact load64_word hmem (by
    simpa only [MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Kraken.Effects.All] using hk)

theorem step_str_sp {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {src : XReg} {off : Int64} {old : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .STR (.low (.reg src) .W64)
      ⟨.low .SP .W64, .imm ⟨.int64 off, none⟩⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hsp : r.SP.toBitVec.toNat % 16 = 0)
    (hmem : dm =⋆ Word64At (r.SP.toBitVec + off.toBitVec) old ⋆ R)
    (hk : ∀ m' : DataMem,
      (m' =⋆ Word64At (r.SP.toBitVec + off.toBitVec) (r.getXReg src).toBitVec ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, m'⟩, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.interpStore,
    AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, Kraken.Effects.All]
  simp only [getRegOrSp_w64, getRegOrZr_w64, Reg64s.getRegOrSp64, Reg64s.getRegOrZr64,
    sp_align_cond_false hsp, Bool.false_eq_true, ↓reduceIte, bv64_ofInt_signed_add]
  exact store64_word hmem (hk _ (storeInt_word hmem))

theorem step_ldp_reg {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {d1 d2 base : XReg} {off : Int64} {v1 v2 : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .LDP (.low (.reg d1) .W64) (.low (.reg d2) .W64)
      ⟨.low (.reg base) .W64, .imm ⟨.int64 off, none⟩⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hmem : dm =⋆ Word64At ((r.getXReg base).toBitVec + off.toBitVec) v1 ⋆
      Word64At ((r.getXReg base).toBitVec + off.toBitVec + 8#64) v2 ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨(r.setXReg d1 v1).setXReg d2 v2, vr, sf, dm⟩, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, MemWidth.bytesv, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, bv64_ofInt_signed_add]
  refine load64_word (by ecancel using hmem) ?_
  exact load64_word (by ecancel using hmem) (by
    simpa only [MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Kraken.Effects.All] using hk)

theorem step_ldp_sp {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {d1 d2 : XReg} {off : Int64} {v1 v2 : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .LDP (.low (.reg d1) .W64) (.low (.reg d2) .W64)
      ⟨.low .SP .W64, .imm ⟨.int64 off, none⟩⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hsp : r.SP.toBitVec.toNat % 16 = 0)
    (hmem : dm =⋆ Word64At (r.SP.toBitVec + off.toBitVec) v1 ⋆
      Word64At (r.SP.toBitVec + off.toBitVec + 8#64) v2 ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨(r.setXReg d1 v1).setXReg d2 v2, vr, sf, dm⟩, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, MemWidth.bytesv, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, sp_align_cond_false hsp,
    Bool.false_eq_true, ↓reduceIte, bv64_ofInt_signed_add]
  refine load64_word (by ecancel using hmem) ?_
  exact load64_word (by ecancel using hmem) (by
    simpa only [MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Kraken.Effects.All] using hk)

theorem step_ldp_sp_post {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {d1 d2 : XReg} {off : Int64} {v1 v2 : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .LDP (.low (.reg d1) .W64) (.low (.reg d2) .W64)
      ⟨.low .SP .W64, .imm ⟨.int64 off, some .Post⟩⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hsp : r.SP.toBitVec.toNat % 16 = 0)
    (hmem : dm =⋆ Word64At r.SP.toBitVec v1 ⋆ Word64At (r.SP.toBitVec + 8#64) v2 ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨((r.setRegOrSp64 .SP (r.SP.toBitVec + off.toBitVec)).setXReg d1 v1).setXReg d2 v2, vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, Reg64s.setRegOrSp,
    MemWidth.bytesv, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, sp_align_cond_false hsp,
    Bool.false_eq_true, ↓reduceIte, bv64_ofInt_signed, bv64_ofInt_signed_add]
  refine load64_word (by ecancel using hmem) ?_
  exact load64_word (by ecancel using hmem) (by
    simpa only [MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Kraken.Effects.All] using hk)

theorem step_stp_reg {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {s1 s2 base : XReg} {off : Int64} {old1 old2 : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .STP (.low (.reg s1) .W64) (.low (.reg s2) .W64)
      ⟨.low (.reg base) .W64, .imm ⟨.int64 off, none⟩⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hmem : dm =⋆ Word64At ((r.getXReg base).toBitVec + off.toBitVec) old1 ⋆
      Word64At ((r.getXReg base).toBitVec + off.toBitVec + 8#64) old2 ⋆ R)
    (hk : ∀ m' : DataMem,
      (m' =⋆ Word64At ((r.getXReg base).toBitVec + off.toBitVec) (r.getXReg s1).toBitVec ⋆
        Word64At ((r.getXReg base).toBitVec + off.toBitVec + 8#64) (r.getXReg s2).toBitVec ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, m'⟩, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, MemWidth.bytesv, Kraken.Effects.All]
  simp only [getRegOrSp_w64, getRegOrZr_w64, Reg64s.getRegOrSp64, Reg64s.getRegOrZr64,
    bv64_ofInt_signed_add]
  refine store64_word_ec (by ecancel using hmem) fun hm1 => ?_
  refine store64_word_ec (by ecancel using hm1) fun hm2 => ?_
  exact hk _ (by ecancel using hm2)

theorem step_stp_sp {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {s1 s2 : XReg} {off : Int64} {old1 old2 : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .STP (.low (.reg s1) .W64) (.low (.reg s2) .W64)
      ⟨.low .SP .W64, .imm ⟨.int64 off, none⟩⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hsp : r.SP.toBitVec.toNat % 16 = 0)
    (hmem : dm =⋆ Word64At (r.SP.toBitVec + off.toBitVec) old1 ⋆
      Word64At (r.SP.toBitVec + off.toBitVec + 8#64) old2 ⋆ R)
    (hk : ∀ m' : DataMem,
      (m' =⋆ Word64At (r.SP.toBitVec + off.toBitVec) (r.getXReg s1).toBitVec ⋆
        Word64At (r.SP.toBitVec + off.toBitVec + 8#64) (r.getXReg s2).toBitVec ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, m'⟩, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, MemWidth.bytesv, Kraken.Effects.All]
  simp only [getRegOrSp_w64, getRegOrZr_w64, Reg64s.getRegOrSp64, Reg64s.getRegOrZr64,
    sp_align_cond_false hsp, Bool.false_eq_true, ↓reduceIte, bv64_ofInt_signed_add]
  refine store64_word_ec (by ecancel using hmem) fun hm1 => ?_
  refine store64_word_ec (by ecancel using hm1) fun hm2 => ?_
  exact hk _ (by ecancel using hm2)

theorem step_stp_sp_pre {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {s1 s2 : XReg} {off : Int64} {old1 old2 : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .STP (.low (.reg s1) .W64) (.low (.reg s2) .W64)
      ⟨.low .SP .W64, .imm ⟨.int64 off, some .Pre⟩⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hsp : r.SP.toBitVec.toNat % 16 = 0)
    (hmem : dm =⋆ Word64At (r.SP.toBitVec + off.toBitVec) old1 ⋆
      Word64At (r.SP.toBitVec + off.toBitVec + 8#64) old2 ⋆ R)
    (hk : ∀ m' : DataMem,
      (m' =⋆ Word64At (r.SP.toBitVec + off.toBitVec) (r.getXReg s1).toBitVec ⋆
        Word64At (r.SP.toBitVec + off.toBitVec + 8#64) (r.getXReg s2).toBitVec ⋆ R) →
      Eventually (step1 prog.toExecutable L) post
        ⟨⟨r.setRegOrSp64 .SP (r.SP.toBitVec + off.toBitVec), vr, sf, m'⟩,
         prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    AddrExpr.checkSPAlignment, AddrExpr.eval, ConstExpr.interp!, Reg64s.setRegOrSp,
    MemWidth.bytesv, Kraken.Effects.All]
  simp only [getRegOrSp_w64, getRegOrZr_w64, Reg64s.getRegOrSp64, Reg64s.getRegOrZr64,
    sp_align_cond_false hsp, Bool.false_eq_true, ↓reduceIte, bv64_ofInt_signed_add]
  refine store64_word_ec (by ecancel using hmem) fun hm1 => ?_
  refine store64_word_ec (by ecancel using hm1) fun hm2 => ?_
  exact hk _ (by ecancel using hm2)

/-! ### Arithmetic, Carry, Multiply, Bitwise, Shifts, Conditional Select -/

theorem step_add_imm {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : XRegOrSp} {imm : Int64}
    (hd : prog[k]? = some (.instr ⟨.W64, .ADD_e (.low dst .W64) (.low src .W64)
      (.imm ⟨.int64 imm, .S0⟩)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrSp64 dst (v + imm.toBitVec), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv : r.getRegOrSp64 src = v := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ExtOrImmReg.interp, ConstExpr.interp!,
    RegWidth.bits, MachineData.setRegOrSp, Reg64s.setRegOrSp, Kraken.Effects.All]
  simp only [getRegOrSp_w64, bv64_ofInt_int64, hv]
  exact hk

theorem step_sub_imm {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : XRegOrSp} {imm : Int64}
    (hd : prog[k]? = some (.instr ⟨.W64, .SUB_e (.low dst .W64) (.low src .W64)
      (.imm ⟨.int64 imm, .S0⟩)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrSp64 dst (v - imm.toBitVec), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv : r.getRegOrSp64 src = v := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ExtOrImmReg.interp, ConstExpr.interp!,
    RegWidth.bits, MachineData.setRegOrSp, Reg64s.setRegOrSp, Kraken.Effects.All]
  simp only [getRegOrSp_w64, bv64_ofInt_int64, hv]
  exact hk

theorem step_adrp {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : XReg} {lbl : Label} {laddr : Int64}
    (hd : prog[k]? = some (.instr ⟨.W64, .ADRP (.low (.reg dst) .W64) (.label lbl)⟩))
    (hlbl : L.label? lbl = some laddr)
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setXReg dst (laddr.toBitVec &&& ~~~0xFFF#64), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Kraken.Effects.All]
  rw [Kraken.Labels.label!_of_label? hlbl, bv64_ofInt_int64]
  exact hk

theorem step_add_lo12 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : XReg} {lbl : Label} {laddr : Int64}
    (hd : prog[k]? = some (.instr ⟨.W64, .ADD_e (.low (.reg dst) .W64) (.low (.reg src) .W64)
      (.imm ⟨.lo12 (.label lbl), .S0⟩)⟩))
    (hlbl : L.label? lbl = some laddr)
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setXReg dst (v + (laddr.toBitVec &&& 0xFFF#64)), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv : (r.getXReg src).toBitVec = v := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ExtOrImmReg.interp, ConstExpr.interp!,
    RegWidth.bits, MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, Kraken.Labels.label!_of_label? hlbl, bv64_ofInt_int64, hv]
  have hlo : (Int64.ofNat (laddr.toBitVec &&& 0xFFF#64).toNat).toBitVec = laddr.toBitVec &&& 0xFFF#64 := by
    change BitVec.ofNat 64 (laddr.toBitVec &&& 0xFFF#64).toNat = laddr.toBitVec &&& 0xFFF#64
    simp [BitVec.ofNat_toNat]
  rw [hlo]
  exact hk

theorem step_orr_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .ORR_s (.low dst .W64) (.low src1 .W64)
      ⟨.low src2 .W64, 0, .LSL⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst (v1 ||| v2), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, hv1, hv2]
  exact hk

theorem step_orn_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .ORN_s (.low dst .W64) (.low src1 .W64)
      ⟨.low src2 .W64, 0, .LSL⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst (v1 ||| ~~~v2), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, hv1, hv2]
  exact hk

theorem step_and_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .AND_s (.low dst .W64) (.low src1 .W64)
      ⟨.low src2 .W64, 0, .LSL⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst (v1 &&& v2), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, hv1, hv2]
  exact hk

theorem step_and_ri {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : XRegOrSp} {src : XRegOrXzr} {imm : Int64}
    (hd : prog[k]? = some (.instr ⟨.W64, .AND_i (.low dst .W64) (.low src .W64) (.int64 imm)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrSp64 dst (v &&& imm.toBitVec), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv : r.getRegOrZr64 src = v := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
    RegWidth.bits, MachineData.setRegOrSp, Reg64s.setRegOrSp, Kraken.Effects.All]
  simp only [getRegOrZr_w64, bv64_ofInt_int64, hv]
  exact hk

theorem step_orr_ri {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : XRegOrSp} {src : XRegOrXzr} {imm : Int64}
    (hd : prog[k]? = some (.instr ⟨.W64, .ORR_i (.low dst .W64) (.low src .W64) (.int64 imm)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrSp64 dst (v ||| imm.toBitVec), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv : r.getRegOrZr64 src = v := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
    RegWidth.bits, MachineData.setRegOrSp, Reg64s.setRegOrSp, Kraken.Effects.All]
  simp only [getRegOrZr_w64, bv64_ofInt_int64, hv]
  exact hk

theorem step_movz {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : XRegOrXzr} {imm : Int64} {sh : MovShift .W64}
    (hd : prog[k]? = some (.instr ⟨.W64, .MOVZ (.low dst .W64) (.int64 imm) sh⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst ((imm.toBitVec &&& 0xFFFF#64) <<< sh.toNat), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
    RegWidth.bits, MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  rw [bv64_ofInt_int64]
  exact hk

theorem step_movn {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : XRegOrXzr} {imm : Int64} {sh : MovShift .W64}
    (hd : prog[k]? = some (.instr ⟨.W64, .MOVN (.low dst .W64) (.int64 imm) sh⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst (~~~((imm.toBitVec &&& 0xFFFF#64) <<< sh.toNat)), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
    RegWidth.bits, MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  rw [bv64_ofInt_int64]
  exact hk

theorem step_ands_i {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : XRegOrXzr} {imm : Int64}
    (hd : prog[k]? = some (.instr ⟨.W64, .ANDS_i (.low dst .W64) (.low src .W64) (.int64 imm)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v : BitVec 64} {r' : Reg64s}
    (hk : ∀ st : StatusFlags,
      st.z = ((v &&& imm.toBitVec) == 0#64) →
      Eventually (step1 prog.toExecutable L) post
        ⟨⟨r', vr, st, dm⟩,
         prog.toExecutable.addrOf (k + 1)⟩)
    (hv : r.getRegOrZr64 src = v := by simp_xreg_fast; rfl)
    (hr' : r.setRegOrZr64 dst (v &&& imm.toBitVec) = r' := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!,
    RegWidth.bits, MachineData.setRegOrZr, Reg64s.setRegOrZr, StatusFlags.from_result, Kraken.Effects.All]
  simp only [getRegOrZr_w64, bv64_ofInt_int64, hv, hr']
  exact hk _ rfl

theorem step_subs_imm {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : XRegOrXzr} {src : XRegOrSp} {imm : Int64}
    (hd : prog[k]? = some (.instr ⟨.W64, .SUBS_e (.low dst .W64) (.low src .W64)
      (.imm ⟨.int64 imm, .S0⟩)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v : BitVec 64} {r' : Reg64s}
    (hk : ∀ st : StatusFlags,
      st.z = ((v - imm.toBitVec) == 0#64) →
      Eventually (step1 prog.toExecutable L) post
        ⟨⟨r', vr, st, dm⟩,
         prog.toExecutable.addrOf (k + 1)⟩)
    (hv : r.getRegOrSp64 src = v := by simp_xreg_fast; rfl)
    (hr' : r.setRegOrZr64 dst (v - imm.toBitVec) = r' := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ExtOrImmReg.interp, ConstExpr.interp!,
    RegWidth.bits, MachineData.setRegOrZr, Reg64s.setRegOrZr,
    StatusFlags.subs, StatusFlags.from_result, Kraken.Effects.All]
  simp only [getRegOrSp_w64, bv64_ofInt_int64, hv, hr']
  exact hk _ rfl

theorem step_adds_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .ADDS_s (.low dst .W64) (.low src1 .W64)
      ⟨.low src2 .W64, 0, .LSL⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : ∀ (v : BitVec 64) (c : Bool) (st : StatusFlags),
      v = v1 + v2 →
      st.c = c →
      (v.toNat : ℤ) + (if c then (2 ^ 64 : ℤ) else 0) =
        (v1.toNat : ℤ) + (v2.toNat : ℤ) →
      Eventually (step1 prog.toExecutable L) post
        ⟨⟨r.setRegOrZr64 dst v, vr, st, dm⟩, prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr,
    StatusFlags.adds, StatusFlags.from_result, Kraken.Effects.All]
  simp only [getRegOrZr_w64, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, hv1, hv2]
  exact hk _ _ _ rfl rfl (adds64_c_eq _ _)

theorem step_adcs_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .ADCS (.low dst .W64) (.low src1 .W64) (.low src2 .W64)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : ∀ (v : BitVec 64) (c : Bool) (st : StatusFlags),
      st.c = c →
      (v.toNat : ℤ) + (if c then (2 ^ 64 : ℤ) else 0) =
        (v1.toNat : ℤ) + (v2.toNat : ℤ) +
          (if sf.c then 1 else 0) →
      Eventually (step1 prog.toExecutable L) post
        ⟨⟨r.setRegOrZr64 dst v, vr, st, dm⟩, prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, StatusFlags.from_result, Kraken.Effects.All]
  simp only [getRegOrZr_w64, hv1, hv2]
  exact hk _ _ _ rfl (adcs64_c_eq _ _ sf.c)

theorem step_adc_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .ADC (.low dst .W64) (.low src1 .W64) (.low src2 .W64)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : ∀ (v : BitVec 64) (c : Bool),
      v = v1 + v2 + BitVec.ofNat 64 sf.c.toNat →
      (v.toNat : ℤ) + (if c then (2 ^ 64 : ℤ) else 0) =
        (v1.toNat : ℤ) + (v2.toNat : ℤ) +
          (if sf.c then 1 else 0) →
      Eventually (step1 prog.toExecutable L) post
        ⟨⟨r.setRegOrZr64 dst v, vr, sf, dm⟩, prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, hv1, hv2]
  exact hk _ _ rfl (adcs64_c_eq _ _ sf.c)

theorem step_subs_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .SUBS_s (.low dst .W64) (.low src1 .W64)
      ⟨.low src2 .W64, 0, .LSL⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : ∀ (v : BitVec 64) (c : Bool) (st : StatusFlags),
      st.c = c →
      (v.toNat : ℤ) - (if !c then (2 ^ 64 : ℤ) else 0) =
        (v1.toNat : ℤ) - (v2.toNat : ℤ) →
      Eventually (step1 prog.toExecutable L) post
        ⟨⟨r.setRegOrZr64 dst v, vr, st, dm⟩, prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ShiftRegExpr.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr,
    StatusFlags.subs, StatusFlags.from_result, Kraken.Effects.All]
  simp only [getRegOrZr_w64, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, hv1, hv2]
  exact hk _ _ _ rfl (subs64_c_eq _ _)

theorem step_sbcs_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .SBCS (.low dst .W64) (.low src1 .W64) (.low src2 .W64)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : ∀ (v : BitVec 64) (c : Bool) (st : StatusFlags),
      st.c = c →
      c = decide (v1.unsigned >=
        v2.unsigned + (if sf.c then (0 : ℤ) else 1)) →
      (v.toNat : ℤ) - (if !c then (2 ^ 64 : ℤ) else 0) =
        (v1.toNat : ℤ) - (v2.toNat : ℤ) -
          (if !sf.c then 1 else 0) →
      Eventually (step1 prog.toExecutable L) post
        ⟨⟨r.setRegOrZr64 dst v, vr, st, dm⟩, prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, StatusFlags.from_result, Kraken.Effects.All]
  simp only [getRegOrZr_w64, hv1, hv2]
  exact hk _ _ _ rfl rfl (sbcs64_c_eq _ _ sf.c)

theorem step_sbc_rr {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .SBC (.low dst .W64) (.low src1 .W64) (.low src2 .W64)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : ∀ (v : BitVec 64) (c : Bool),
      v = v1 - v2 - BitVec.ofNat 64 (!sf.c).toNat →
      (v.toNat : ℤ) - (if !c then (2 ^ 64 : ℤ) else 0) =
        (v1.toNat : ℤ) - (v2.toNat : ℤ) -
          (if !sf.c then 1 else 0) →
      Eventually (step1 prog.toExecutable L) post
        ⟨⟨r.setRegOrZr64 dst v, vr, sf, dm⟩, prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, hv1, hv2]
  exact hk _ _ rfl (sbcs64_c_eq _ _ sf.c)

theorem step_mul {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .MADD (.low dst .W64) (.low src1 .W64) (.low src2 .W64) (.low .XZR .W64)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst (v1 * v2), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, getRegOrZr64_xzr, BitVec.add_zero, hv1, hv2]
  exact hk

theorem step_umulh {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .UMULH (.low dst .W64) (.low src1 .W64) (.low src2 .W64)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst
          ((BitVec.ofInt 128 (v1.unsigned * v2.unsigned)).extractLsb' 64 64),
        vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegWidth.bits,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, hv1, hv2]
  exact hk

theorem step_ubfm_lsl32 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .UBFM (.low dst .W64) (.low src .W64) 32 31⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst (v <<< 32), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv : r.getRegOrZr64 src = v := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, hv]
  have heq : evalUBFM (w := .W64) v 32 31 = v <<< 32 := by
    dsimp only [evalUBFM, BitVec.take, RegWidth.bits, MemWidth.bits]; grind
  rw [heq]
  exact hk

theorem step_ubfm_lsr32 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .UBFM (.low dst .W64) (.low src .W64) 32 63⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst (v >>> 32), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv : r.getRegOrZr64 src = v := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, hv]
  have heq : evalUBFM (w := .W64) v 32 63 = v >>> 32 := by
    dsimp only [evalUBFM, BitVec.take, RegWidth.bits, MemWidth.bits]; grind
  rw [heq]
  exact hk

theorem step_extr1 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W64, .EXTR (.low dst .W64) (.low src1 .W64) (.low src2 .W64) 1⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst ((v1 <<< 63) ||| (v2 >>> 1)), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegWidth.bits,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, hv1, hv2]
  exact hk

theorem step_csel {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr} {cond : CondCode}
    (hd : prog[k]? = some (.instr ⟨.W64, .CSEL (.low dst .W64) (.low src1 .W64) (.low src2 .W64) cond⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst (if cond.interp sf then v1 else v2), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, hv1, hv2]
  exact hk

theorem step_csinc {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr} {cond : CondCode}
    (hd : prog[k]? = some (.instr ⟨.W64, .CSINC (.low dst .W64) (.low src1 .W64) (.low src2 .W64) cond⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst (if cond.interp sf then v1 else v2 + 1#64), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, RegWidth.bits,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, hv1, hv2]
  exact hk

theorem step_csinv {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr} {cond : CondCode}
    (hd : prog[k]? = some (.instr ⟨.W64, .CSINV (.low dst .W64) (.low src1 .W64) (.low src2 .W64) cond⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setRegOrZr64 dst (if cond.interp sf then v1 else ~~~v2), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, Kraken.Effects.All]
  simp only [getRegOrZr_w64, hv1, hv2]
  exact hk

/-! ### Control Flow (`ret`, `b`, `bl`, `cbnz`, `tbz`) -/

theorem step_ret {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    (hd : prog[k]? = some (.instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {ra : Int64} {post : @Post MachineState}
    (hlr : r.X30.toBitVec = ra.toBitVec)
    (hk : post ⟨⟨r, vr, sf, dm⟩, ra⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, BitVec.signed, Kraken.Effects.All]
  simp only [getRegOrZr_w64, Reg64s.getRegOrZr64, Reg64s.getXReg, hlr]
  have hra : Int64.ofInt ra.toBitVec.toInt = ra := by
    apply Int64.toBitVec_inj.mp
    change BitVec.ofInt 64 ra.toBitVec.toInt = ra.toBitVec
    exact BitVec.ofInt_toInt
  rw [hra]
  exact .done _ hk

theorem step_b_label {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {lbl : Label} {target : Int64}
    (hd : prog[k]? = some (.instr ⟨.W64, .B (.label lbl)⟩))
    (hlbl : L.label? lbl = some target)
    {s : MachineData} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post ⟨s, target⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Kraken.Effects.All]
  rw [Kraken.Labels.label!_of_label? hlbl]
  exact hk

theorem step_bl_label {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {lbl : Label} {target : Int64}
    (hd : prog[k]? = some (.instr ⟨.W64, .BL (.label lbl)⟩))
    (hlbl : L.label? lbl = some target)
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setXReg .X30 (prog.toExecutable.addrOf (k + 1)).toBitVec, vr, sf, dm⟩, target⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Kraken.Effects.All]
  rw [Kraken.Labels.label!_of_label? hlbl, bv64_ofInt_int64]
  exact hk

theorem step_cbnz_label {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {reg : XReg} {lbl : Label} {target : Int64}
    (hd : prog[k]? = some (.instr ⟨.W64, .CBNZ (.low (.reg reg) .W64) (.label lbl)⟩))
    (hlbl : L.label? lbl = some target)
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (htaken : (r.getXReg reg).toBitVec ≠ 0#64 →
      Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, target⟩)
    (hfall : (r.getXReg reg).toBitVec = 0#64 →
      Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, Kraken.Effects.All]
  simp only [getRegOrZr_w64, Reg64s.getRegOrZr64, show (0 : BitVec 64) = 0#64 from rfl]
  by_cases h0 : (r.getXReg reg).toBitVec = 0#64
  · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact hfall h0
  · simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte, Kraken.Labels.label!_of_label? hlbl]
    exact htaken h0

/-! ### 32-bit GPR instructions used in `select_w5` / `select_w6` -/

theorem step_movz_w32 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : XReg} {imm : Int64}
    (hd : prog[k]? = some (.instr ⟨.W32, .MOVZ (.low (.reg dst) .W32) (.int64 imm) .LSL0⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setXReg dst (((BitVec.ofInt 32 imm.toInt) &&& 0xFFFF#32).zeroExtend 64), vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.interp!, RegWidth.bits,
    MovShift.toNat, MachineData.setRegOrZr, Reg64s.setRegOrZr, Reg64s.setRegOrZr64, Kraken.Effects.All]
  simpa only [BitVec.shiftLeft_zero] using hk

theorem step_add_imm_w32 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src : XReg} {imm : Int64}
    (hd : prog[k]? = some (.instr ⟨.W32, .ADD_e (.low (.reg dst) .W32) (.low (.reg src) .W32)
      (.imm ⟨.int64 imm, .S0⟩)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setXReg dst (((v.take 32) + BitVec.ofInt 32 imm.toInt).zeroExtend 64),
        vr, sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv : (r.getXReg src).toBitVec = v := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ExtOrImmReg.interp, ConstExpr.interp!,
    RegWidth.bits, MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Kraken.Effects.All]
  simp only [getRegOrSp_w32, Reg64s.getRegOrSp64, hv]
  exact hk

theorem step_subs_rr_w32 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src1 src2 : XRegOrXzr}
    (hd : prog[k]? = some (.instr ⟨.W32, .SUBS_s (.low dst .W32) (.low src1 .W32)
      ⟨.low src2 .W32, 0, .LSL⟩⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v1 v2 : BitVec 64} {r' : Reg64s}
    (hk : ∀ st : StatusFlags,
      st.z = ((v1.take 32) == (v2.take 32)) →
      Eventually (step1 prog.toExecutable L) post
        ⟨⟨r', vr, st, dm⟩,
         prog.toExecutable.addrOf (k + 1)⟩)
    (hv1 : r.getRegOrZr64 src1 = v1 := by simp_xreg_fast; rfl)
    (hv2 : r.getRegOrZr64 src2 = v2 := by simp_xreg_fast; rfl)
    (hr' : r.setRegOrZr64 dst (((v1.take 32) - (v2.take 32)).zeroExtend 64) = r' := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ShiftRegExpr.interp, RegWidth.bits,
    MachineData.setRegOrZr, Reg64s.setRegOrZr,
    StatusFlags.subs, StatusFlags.from_result, Kraken.Effects.All]
  simp only [getRegOrZr_w32, show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero, hv1, hv2, hr']
  refine hk _ ?_
  have hsub (a b : BitVec 32) : (a - b == BitVec.zero 32) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, BitVec.zero]
    constructor <;> (intro h; grind)
  exact hsub _ _

theorem step_tbz_w32 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {reg : XReg} {bit : Nat} {lbl : Label} {target : Int64}
    (hd : prog[k]? = some (.instr ⟨.W32, .TBZ (.low (.reg reg) .W32) bit (.label lbl)⟩))
    (hlbl : L.label? lbl = some target)
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (htaken : ((r.getXReg reg).toBitVec.take 32).getLsbD bit = false →
      Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, target⟩)
    (hfall : ((r.getXReg reg).toBitVec.take 32).getLsbD bit = true →
      Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, ConstExpr.evalBranchTarget,
    ConstExpr.interp!, RegWidth.bits, Kraken.Effects.All]
  simp only [getRegOrZr_w32, Reg64s.getRegOrZr64]
  cases hb : ((r.getXReg reg).toBitVec.take 32).getLsbD bit
  · simp only [beq_self_eq_true, ↓reduceIte, Kraken.Labels.label!_of_label? hlbl]
    exact htaken hb
  · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
    exact hfall hb

/-! ### NEON SIMD instructions (`movi`, `dup`, `bit`, `ld1`, `st1`) -/

theorem step_movi_zero {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : VReg}
    (hd : prog[k]? = some (.instr ⟨.W64, .MOVI dst (.byte .W128 0)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r, vr.set dst 0#128, sf, dm⟩, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setVReg, Kraken.Effects.All]
  have h0 : MoviOp.eval (.byte .W128 0) = 0#128 := by decide
  rw [h0]
  exact hk

theorem step_dup_2d {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst : VReg} {src : XReg}
    (hd : prog[k]? = some (.instr ⟨.W64, .DUP dst .D2 (.low (.reg src) .W64)⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {v : BitVec 64}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r, vr.set dst (v ++ v), sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hv : (r.getXReg src).toBitVec = v := by simp_xreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, VecDupArrange.eval,
    MachineData.setVReg, Kraken.Effects.All]
  simp only [getRegOrZr_w64, Reg64s.getRegOrZr64, hv]
  exact hk

theorem step_bit_16b {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {dst src mask : VReg}
    (hd : prog[k]? = some (.instr ⟨.W64, .BIT dst src mask .W128⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    {vd vs vm : BitVec 128}
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r, vr.set dst ((vs &&& vm) ||| (vd &&& ~~~vm)), sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hdst : vr.get dst = vd := by simp_vreg_fast; rfl)
    (hsrc : vr.get src = vs := by simp_vreg_fast; rfl)
    (hmask : vr.get mask = vm := by simp_vreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setVReg, Kraken.Effects.All]
  rw [hdst, hsrc, hmask]
  exact hk

theorem step_ld1_1_2d_post {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {v0 r0 : VReg} {base : XReg} {lo0 hi0 baseVal : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .LD1 v0 .R1 .D2 (.low (.reg base) .W64) .imm⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hmem : dm =⋆
      Word64At (r.getXReg base).toBitVec lo0 ⋆
      Word64At ((r.getXReg base).toBitVec + 8#64) hi0 ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setXReg base (baseVal + 16#64),
        vr.set r0 (hi0 ++ lo0), sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hbase : (r.getXReg base).toBitVec = baseVal := by simp_xreg_fast; rfl)
    (hr0 : v0.next 0 = r0 := by simp_vreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, checkBaseSPAlignment,
    VecListCount.toNat, VecArrange.bytes, VecArrange.width, VecWidth.bytes, MemWidth.bytesv, MemWidth.bytes,
    loadVecList, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, Nat.zero_mul, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  refine load64_word (by ecancel using hmem) ?_
  refine load64_word (by ecancel using hmem) ?_
  dsimp only [MachineData.setVReg, loadVecList, applyVecPostIndex,
    MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Kraken.Effects.All]
  rw [hbase, hr0]
  exact hk

theorem step_ld1_2_2d_post {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {v0 r0 r1 : VReg} {base : XReg} {lo0 hi0 lo1 hi1 baseVal : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .LD1 v0 .R2 .D2 (.low (.reg base) .W64) .imm⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hmem : dm =⋆
      Word64At (r.getXReg base).toBitVec lo0 ⋆
      Word64At ((r.getXReg base).toBitVec + 8#64) hi0 ⋆
      Word64At ((r.getXReg base).toBitVec + 16#64) lo1 ⋆
      Word64At ((r.getXReg base).toBitVec + 24#64) hi1 ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setXReg base (baseVal + 32#64),
        (vr.set r0 (hi0 ++ lo0)).set r1 (hi1 ++ lo1), sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hbase : (r.getXReg base).toBitVec = baseVal := by simp_xreg_fast; rfl)
    (hr0 : v0.next 0 = r0 := by simp_vreg_fast; rfl)
    (hr1 : v0.next 1 = r1 := by simp_vreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, checkBaseSPAlignment,
    VecListCount.toNat, VecArrange.bytes, VecArrange.width, VecWidth.bytes, MemWidth.bytesv, MemWidth.bytes,
    loadVecList, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, Nat.zero_add, Nat.reduceAdd, Nat.zero_mul, Nat.one_mul,
    Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  refine load64_word (by ecancel using hmem) ?_
  refine load64_word (by ecancel using hmem) ?_
  dsimp only [MachineData.setVReg, loadVecList, VecArrange.width, VecArrange.bytes, VecWidth.bytes,
    MemWidth.bytesv, MemWidth.bytes, Kraken.Effects.All]
  refine load64_word (by ecancel using hmem) ?_
  refine load64_word (by ecancel using hmem) ?_
  dsimp only [MachineData.setVReg, loadVecList, applyVecPostIndex,
    MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Kraken.Effects.All]
  rw [hbase, hr0, hr1]
  exact hk

theorem step_ld1_4_2d_post {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {v0 r0 r1 r2 r3 : VReg} {base : XReg} {lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 baseVal : BitVec 64} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .LD1 v0 .R4 .D2 (.low (.reg base) .W64) .imm⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hmem : dm =⋆
      Word64At (r.getXReg base).toBitVec lo0 ⋆
      Word64At ((r.getXReg base).toBitVec + 8#64) hi0 ⋆
      Word64At ((r.getXReg base).toBitVec + 16#64) lo1 ⋆
      Word64At ((r.getXReg base).toBitVec + 24#64) hi1 ⋆
      Word64At ((r.getXReg base).toBitVec + 32#64) lo2 ⋆
      Word64At ((r.getXReg base).toBitVec + 40#64) hi2 ⋆
      Word64At ((r.getXReg base).toBitVec + 48#64) lo3 ⋆
      Word64At ((r.getXReg base).toBitVec + 56#64) hi3 ⋆ R)
    (hk : Eventually (step1 prog.toExecutable L) post
      ⟨⟨r.setXReg base (baseVal + 64#64),
        (((vr.set r0 (hi0 ++ lo0)).set r1 (hi1 ++ lo1)).set
          r2 (hi2 ++ lo2)).set r3 (hi3 ++ lo3), sf, dm⟩,
       prog.toExecutable.addrOf (k + 1)⟩)
    (hbase : (r.getXReg base).toBitVec = baseVal := by simp_xreg_fast; rfl)
    (hr0 : v0.next 0 = r0 := by simp_vreg_fast; rfl)
    (hr1 : v0.next 1 = r1 := by simp_vreg_fast; rfl)
    (hr2 : v0.next 2 = r2 := by simp_vreg_fast; rfl)
    (hr3 : v0.next 3 = r3 := by simp_vreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, checkBaseSPAlignment,
    VecListCount.toNat, VecArrange.bytes, VecArrange.width, VecWidth.bytes, MemWidth.bytesv, MemWidth.bytes,
    loadVecList, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, Nat.zero_add, Nat.reduceAdd, Nat.zero_mul, Nat.one_mul,
    Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  refine load64_word (by ecancel using hmem) ?_
  refine load64_word (by ecancel using hmem) ?_
  dsimp only [MachineData.setVReg, loadVecList, VecArrange.width, VecArrange.bytes, VecWidth.bytes,
    MemWidth.bytesv, MemWidth.bytes, Kraken.Effects.All]
  refine load64_word (by ecancel using hmem) ?_
  refine load64_word (by ecancel using hmem) ?_
  dsimp only [MachineData.setVReg, loadVecList, VecArrange.width, VecArrange.bytes, VecWidth.bytes,
    MemWidth.bytesv, MemWidth.bytes, Kraken.Effects.All]
  refine load64_word (by ecancel using hmem) ?_
  refine load64_word (by ecancel using hmem) ?_
  dsimp only [MachineData.setVReg, loadVecList, VecArrange.width, VecArrange.bytes, VecWidth.bytes,
    MemWidth.bytesv, MemWidth.bytes, Kraken.Effects.All]
  refine load64_word (by ecancel using hmem) ?_
  refine load64_word (by ecancel using hmem) ?_
  dsimp only [MachineData.setVReg, loadVecList, applyVecPostIndex,
    MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Kraken.Effects.All]
  rw [hbase, hr0, hr1, hr2, hr3]
  exact hk

theorem step_st1_1_2d_none {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {v0 : VReg} {base : XReg} {old0 old1 : BitVec 64} {val0 : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .ST1 v0 .R1 .D2 (.low (.reg base) .W64) .none⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hmem : dm =⋆
      Word64At (r.getXReg base).toBitVec old0 ⋆
      Word64At ((r.getXReg base).toBitVec + 8#64) old1 ⋆ R)
    (hk : ∀ m' : DataMem,
      (m' =⋆ Word64At (r.getXReg base).toBitVec (val0.take 64) ⋆
        Word64At ((r.getXReg base).toBitVec + 8#64) (val0.drop 64) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, m'⟩, prog.toExecutable.addrOf (k + 1)⟩)
    (hval0 : vr.get (v0.next 0) = val0 := by simp_vreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, checkBaseSPAlignment,
    VecListCount.toNat, VecArrange.bytes, VecArrange.width, VecWidth.bytes, MemWidth.bytesv, MemWidth.bytes,
    storeVecList, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, Nat.zero_mul, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  refine store64_word_ec (by ecancel using hmem) fun hm1 => ?_
  refine store64_word_ec (by ecancel using hm1) fun hm2 => ?_
  dsimp only [storeVecList, applyVecPostIndex, Kraken.Effects.All]
  subst hval0
  exact hk _ (by ecancel using hm2)

theorem step_st1_2_2d_none {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {v0 : VReg} {base : XReg} {old0 old1 old2 old3 : BitVec 64} {val0 val1 : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .ST1 v0 .R2 .D2 (.low (.reg base) .W64) .none⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hmem : dm =⋆
      Word64At (r.getXReg base).toBitVec old0 ⋆
      Word64At ((r.getXReg base).toBitVec + 8#64) old1 ⋆
      Word64At ((r.getXReg base).toBitVec + 16#64) old2 ⋆
      Word64At ((r.getXReg base).toBitVec + 24#64) old3 ⋆ R)
    (hk : ∀ m' : DataMem,
      (m' =⋆
        Word64At (r.getXReg base).toBitVec (val0.take 64) ⋆
        Word64At ((r.getXReg base).toBitVec + 8#64) (val0.drop 64) ⋆
        Word64At ((r.getXReg base).toBitVec + 16#64) (val1.take 64) ⋆
        Word64At ((r.getXReg base).toBitVec + 24#64) (val1.drop 64) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, m'⟩, prog.toExecutable.addrOf (k + 1)⟩)
    (hval0 : vr.get (v0.next 0) = val0 := by simp_vreg_fast; rfl)
    (hval1 : vr.get (v0.next 1) = val1 := by simp_vreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, checkBaseSPAlignment,
    VecListCount.toNat, VecArrange.bytes, VecArrange.width, VecWidth.bytes, MemWidth.bytesv, MemWidth.bytes,
    storeVecList, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, Nat.zero_add, Nat.reduceAdd, Nat.zero_mul, Nat.one_mul,
    Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  refine store64_word_ec (by ecancel using hmem) fun hm1 => ?_
  refine store64_word_ec (by ecancel using hm1) fun hm2 => ?_
  dsimp only [storeVecList, VecArrange.width, VecArrange.bytes, VecWidth.bytes, MemWidth.bytesv, MemWidth.bytes, Kraken.Effects.All]
  refine store64_word_ec (by ecancel using hm2) fun hm3 => ?_
  refine store64_word_ec (by ecancel using hm3) fun hm4 => ?_
  dsimp only [storeVecList, applyVecPostIndex, Kraken.Effects.All]
  subst hval0; subst hval1
  exact hk _ (by ecancel using hm4)

theorem step_st1_4_2d_post {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat}
    {v0 : VReg} {base : XReg} {old0 old1 old2 old3 old4 old5 old6 old7 baseVal : BitVec 64}
    {val0 val1 val2 val3 : BitVec 128} {R : DataMem → Prop}
    (hd : prog[k]? = some (.instr ⟨.W64, .ST1 v0 .R4 .D2 (.low (.reg base) .W64) .imm⟩))
    {r : Reg64s} {vr : VRegs} {sf : StatusFlags} {dm : DataMem} {post : @Post MachineState}
    (hmem : dm =⋆
      Word64At (r.getXReg base).toBitVec old0 ⋆
      Word64At ((r.getXReg base).toBitVec + 8#64) old1 ⋆
      Word64At ((r.getXReg base).toBitVec + 16#64) old2 ⋆
      Word64At ((r.getXReg base).toBitVec + 24#64) old3 ⋆
      Word64At ((r.getXReg base).toBitVec + 32#64) old4 ⋆
      Word64At ((r.getXReg base).toBitVec + 40#64) old5 ⋆
      Word64At ((r.getXReg base).toBitVec + 48#64) old6 ⋆
      Word64At ((r.getXReg base).toBitVec + 56#64) old7 ⋆ R)
    (hk : ∀ m' : DataMem,
      (m' =⋆
        Word64At (r.getXReg base).toBitVec (val0.take 64) ⋆
        Word64At ((r.getXReg base).toBitVec + 8#64) (val0.drop 64) ⋆
        Word64At ((r.getXReg base).toBitVec + 16#64) (val1.take 64) ⋆
        Word64At ((r.getXReg base).toBitVec + 24#64) (val1.drop 64) ⋆
        Word64At ((r.getXReg base).toBitVec + 32#64) (val2.take 64) ⋆
        Word64At ((r.getXReg base).toBitVec + 40#64) (val2.drop 64) ⋆
        Word64At ((r.getXReg base).toBitVec + 48#64) (val3.take 64) ⋆
        Word64At ((r.getXReg base).toBitVec + 56#64) (val3.drop 64) ⋆ R) →
      Eventually (step1 prog.toExecutable L) post
        ⟨⟨r.setXReg base (baseVal + 64#64), vr, sf, m'⟩,
         prog.toExecutable.addrOf (k + 1)⟩)
    (hbase : (r.getXReg base).toBitVec = baseVal := by simp_xreg_fast; rfl)
    (hval0 : vr.get (v0.next 0) = val0 := by simp_vreg_fast; rfl)
    (hval1 : vr.get (v0.next 1) = val1 := by simp_vreg_fast; rfl)
    (hval2 : vr.get (v0.next 2) = val2 := by simp_vreg_fast; rfl)
    (hval3 : vr.get (v0.next 3) = val3 := by simp_vreg_fast; rfl) :
    Eventually (step1 prog.toExecutable L) post ⟨⟨r, vr, sf, dm⟩, prog.toExecutable.addrOf k⟩ := by
  refine step_at hd ?_
  dsimp only [Directive.interp, Instr.interp, Operation.interp, checkBaseSPAlignment,
    VecListCount.toNat, VecArrange.bytes, VecArrange.width, VecWidth.bytes, MemWidth.bytesv, MemWidth.bytes,
    storeVecList, Kraken.Effects.All]
  simp only [getRegOrSp_w64, Reg64s.getRegOrSp64, Nat.zero_add, Nat.reduceAdd, Nat.zero_mul, Nat.one_mul,
    Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  refine store64_word_ec (by ecancel using hmem) fun hm1 => ?_
  refine store64_word_ec (by ecancel using hm1) fun hm2 => ?_
  dsimp only [storeVecList, VecArrange.width, VecArrange.bytes, VecWidth.bytes, MemWidth.bytesv, MemWidth.bytes, Kraken.Effects.All]
  refine store64_word_ec (by ecancel using hm2) fun hm3 => ?_
  refine store64_word_ec (by ecancel using hm3) fun hm4 => ?_
  dsimp only [storeVecList, VecArrange.width, VecArrange.bytes, VecWidth.bytes, MemWidth.bytesv, MemWidth.bytes, Kraken.Effects.All]
  refine store64_word_ec (by ecancel using hm4) fun hm5 => ?_
  refine store64_word_ec (by ecancel using hm5) fun hm6 => ?_
  dsimp only [storeVecList, VecArrange.width, VecArrange.bytes, VecWidth.bytes, MemWidth.bytesv, MemWidth.bytes, Kraken.Effects.All]
  refine store64_word_ec (by ecancel using hm6) fun hm7 => ?_
  refine store64_word_ec (by ecancel using hm7) fun hm8 => ?_
  dsimp only [storeVecList, applyVecPostIndex,
    MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Kraken.Effects.All]
  subst hbase; subst hval0; subst hval1; subst hval2; subst hval3
  exact hk _ (by ecancel using hm8)

end P384.InstrRules
