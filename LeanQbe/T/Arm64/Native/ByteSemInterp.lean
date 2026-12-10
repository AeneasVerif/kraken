module

public import LeanQbe.T.Arm64.Native.ByteSemDecode

/-!
# Semantic Equivalence of Normalized & Decoded AArch64 Instructions

Proves that canonical normalization `normInstr` and external-ISA decoding
(`ArmXmlKrakenDecodeRel` → `decodeToKraken`) preserve `Kraken.AArch64.Instr.interp`
bit-for-bit against any label map `labels` agreeing with `labelsNat` at `base + off`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Kraken
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge

/-! ## 1. Sub-Expression Semantic Equivalence -/

private theorem constExpr_interp_eq_of_norm {L₁ L₂ : Labels}
    (p : Std.Rco Int64) {c c' : ConstExpr} (h : normConstExpr c = some c') :
    (@ConstExpr.interp! L₁ c p) = (@ConstExpr.interp! L₂ c' p) := by
  unfold normConstExpr at h
  cases hev : evalConstInt c with
  | error _ => simp [hev] at h
  | ok v =>
    rw [hev] at h
    dsimp only at h
    injection h with hc
    subst hc
    rw [@evalConstInt_interp L₁ p c v hev]
    rfl

private theorem logImm_bv_eq {L₁ L₂ : Labels}
    (p : Std.Rco Int64) (w : RegWidth) {c c' : ConstExpr} (h : normLogImmExpr w c = some c') :
    BitVec.ofInt w.bits (@ConstExpr.interp! L₁ c p).toInt =
      BitVec.ofInt w.bits (@ConstExpr.interp! L₂ c' p).toInt := by
  unfold normLogImmExpr at h
  cases hev : evalConstInt c with
  | error _ => simp [hev] at h
  | ok v =>
    rw [hev] at h
    dsimp only at h
    injection h with hc
    subst hc
    rw [@evalConstInt_interp L₁ p c v hev]
    cases w
    · dsimp only [RegWidth.bits, ConstExpr.interp!]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt]
      have h1 : (((BitVec.ofInt 64 v).setWidth 32).setWidth 64).toNat =
          (BitVec.ofInt 64 v).toNat % 2 ^ 32 := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt
          (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 32 < 2 ^ 64))
      have hsub : (Int64.ofBitVec (((BitVec.ofInt 64 v).setWidth 32).setWidth 64)).toInt =
          (BitVec.ofInt 64 v).toNat % 2 ^ 32 := by
        change ((((BitVec.ofInt 64 v).setWidth 32).setWidth 64).toInt : Int) = _
        rw [BitVec.toInt_eq_toNat_cond, h1]
        have hmod : (BitVec.ofInt 64 v).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        split <;> omega
      have h2 : (Int64.ofInt v).toInt = (BitVec.ofInt 64 v).toInt :=
        congrArg BitVec.toInt (Int64.toBitVec_ofInt v)
      simp only [MemWidth.bits]
      rw [hsub, h2, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
      have hm : (2 ^ 64 : Int) = 2 ^ 32 * 2 ^ 32 := by decide
      split <;> omega
    · dsimp only [RegWidth.bits, ConstExpr.interp!]
      have hbv : Int64.ofBitVec (BitVec.ofInt 64 v) = Int64.ofInt v := by
        apply int64_eq_of_toBitVec_eq
        simp [Int64.toBitVec_ofInt]
      rw [hbv]

private theorem extOrImmReg_interp_eq {L₁ L₂ : Labels}
    (w : RegWidth) (regs : Reg64s) (p : Std.Rco Int64) {rhs rhs' : ExtOrImmReg}
    (h : normExtOrImmReg rhs = some rhs') :
    @ExtOrImmReg.interp L₁ w rhs regs p = @ExtOrImmReg.interp L₂ w rhs' regs p := by
  cases rhs with
  | ext er =>
    simp only [normExtOrImmReg, Option.some.injEq] at h
    subst h
    rfl
  | imm im =>
    rcases im with ⟨imm, shift⟩
    simp only [normExtOrImmReg, bind, Option.bind] at h
    cases hc : normConstExpr imm with
    | none => rw [hc] at h; cases h
    | some imm' =>
      rw [hc] at h
      dsimp only at h
      injection h with heq
      subst heq
      have hci := @constExpr_interp_eq_of_norm L₁ L₂ p imm imm' hc
      simp only [ExtOrImmReg.interp, hci]

private theorem addrExpr_eval_eq {L₁ L₂ : Labels}
    (s : MachineData) (p : Std.Rco Int64) {a a' : AddrExpr} (h : normAddrExpr a = some a') :
    a'.base = a.base ∧ @AddrExpr.eval L₁ a s p = @AddrExpr.eval L₂ a' s p := by
  rcases a with ⟨base, off⟩
  cases off with
  | reg re =>
    simp only [normAddrExpr, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | imm im =>
    rcases im with ⟨imm, idx⟩
    simp only [normAddrExpr, bind, Option.bind] at h
    cases hc : normConstExpr imm with
    | none => rw [hc] at h; cases h
    | some imm' =>
      rw [hc] at h
      dsimp only at h
      injection h with ha
      subst ha
      have hci := @constExpr_interp_eq_of_norm L₁ L₂ p imm imm' hc
      refine ⟨rfl, ?_⟩
      simp only [AddrExpr.eval, hci]

private theorem addrExpr_checkSP_eq (s : MachineData) {a a' : AddrExpr} (hb : a'.base = a.base)
    (ok : Unit → Effects) :
    a.checkSPAlignment s ok = a'.checkSPAlignment s ok := by
  unfold AddrExpr.checkSPAlignment
  rw [hb]

private theorem unscaledAddrExpr_eval_eq {L₁ L₂ : Labels}
    (s : MachineData) (p : Std.Rco Int64) {u u' : UnscaledAddrExpr}
    (h : normUnscaledAddrExpr u = some u') :
    u'.base = u.base ∧
      @UnscaledAddrExpr.eval L₁ u s p = @UnscaledAddrExpr.eval L₂ u' s p := by
  rcases u with ⟨base, imm⟩
  simp only [normUnscaledAddrExpr, bind, Option.bind] at h
  cases hc : normConstExpr imm with
  | none => rw [hc] at h; cases h
  | some imm' =>
    rw [hc] at h; dsimp only at h; injection h with hu; subst hu
    have hci := @constExpr_interp_eq_of_norm L₁ L₂ p imm imm' hc
    exact ⟨rfl, by simp only [UnscaledAddrExpr.eval, hci]⟩

private theorem unscaledAddrExpr_checkSP_eq (s : MachineData) {u u' : UnscaledAddrExpr}
    (hb : u'.base = u.base) (ok : Unit → Effects) :
    u.checkSPAlignment s ok = u'.checkSPAlignment s ok := by
  unfold UnscaledAddrExpr.checkSPAlignment
  rw [hb]

private theorem unscaledAddrExpr_interpLoad_eq {L₁ L₂ : Labels}
    {w : MemWidth} (s : MachineData) (p : Std.Rco Int64) {u u' : UnscaledAddrExpr}
    (h : normUnscaledAddrExpr u = some u') (ret : w.type → MachineData → Effects) :
    @UnscaledAddrExpr.interpLoad L₁ w u s p ret =
      @UnscaledAddrExpr.interpLoad L₂ w u' s p ret := by
  obtain ⟨hb, hev⟩ := unscaledAddrExpr_eval_eq (L₁ := L₁) (L₂ := L₂) s p h
  unfold UnscaledAddrExpr.interpLoad
  rw [unscaledAddrExpr_checkSP_eq s hb]
  congr 1; funext _; rw [hev]

private theorem unscaledAddrExpr_interpStore_eq {L₁ L₂ : Labels}
    {w : MemWidth} (s : MachineData) (p : Std.Rco Int64) {u u' : UnscaledAddrExpr}
    (h : normUnscaledAddrExpr u = some u') (val : w.type) (next : MachineData → Effects) :
    @UnscaledAddrExpr.interpStore L₁ w u s p val next =
      @UnscaledAddrExpr.interpStore L₂ w u' s p val next := by
  obtain ⟨hb, hev⟩ := unscaledAddrExpr_eval_eq (L₁ := L₁) (L₂ := L₂) s p h
  unfold UnscaledAddrExpr.interpStore
  rw [unscaledAddrExpr_checkSP_eq s hb]
  congr 1; funext _; rw [hev]

private theorem addrExpr_interpLoad_eq {L₁ L₂ : Labels}
    {w : MemWidth} (s : MachineData) (p : Std.Rco Int64) {a a' : AddrExpr}
    (h : normAddrExpr a = some a') (ret : w.type → MachineData → Effects) :
    @AddrExpr.interpLoad L₁ w a s p ret = @AddrExpr.interpLoad L₂ w a' s p ret := by
  obtain ⟨hb, hev⟩ := addrExpr_eval_eq (L₁ := L₁) (L₂ := L₂) s p h
  unfold AddrExpr.interpLoad
  rw [addrExpr_checkSP_eq s hb]
  congr 1
  funext _
  rw [hev]

private theorem addrExpr_interpStore_eq {L₁ L₂ : Labels}
    {w : MemWidth} (s : MachineData) (p : Std.Rco Int64) {a a' : AddrExpr}
    (h : normAddrExpr a = some a') (val : w.type) (next : MachineData → Effects) :
    @AddrExpr.interpStore L₁ w a s p val next =
      @AddrExpr.interpStore L₂ w a' s p val next := by
  obtain ⟨hb, hev⟩ := addrExpr_eval_eq (L₁ := L₁) (L₂ := L₂) s p h
  unfold AddrExpr.interpStore
  rw [addrExpr_checkSP_eq s hb]
  congr 1
  funext _
  rw [hev]

private theorem literal_interpLoad_eq {L₁ L₂ : Labels}
    {w : MemWidth} (s : MachineData) (p : Std.Rco Int64) {l l' : Literal}
    (h : normLiteral l = some l') (ret : w.type → MachineData → Effects) :
    @Literal.interpLoad L₁ w l s p ret = @Literal.interpLoad L₂ w l' s p ret := by
  cases l with
  | addr _ => simp [normLiteral] at h
  | pool lp =>
    simp only [normLiteral] at h
    cases hev : evalConstInt lp.expr with
    | error _ => rw [hev] at h; cases h
    | ok v =>
      rw [hev] at h
      dsimp only at h
      injection h with hl
      subst hl
      simp only [Literal.interpLoad, @evalConstInt_interp L₁ p lp.expr v hev]
      have hbv : Int64.ofBitVec (UInt64.ofBitVec (BitVec.ofInt 64 v)).toBitVec = Int64.ofInt v := by
        apply int64_eq_of_toBitVec_eq
        simp [Int64.toBitVec_ofInt]
      dsimp only [ConstExpr.interp!]
      rw [hbv]

private theorem evalBranchTarget_eq {base : Int64} {off : Nat}
    {labelsNat : String → Option Nat} {L dummy : Labels}
    (hlab : ∀ sym tgt, labelsNat sym = some tgt → L.label! sym = base + Int64.ofNat tgt)
    {tgt tgt' : ConstExpr} (h : normBranchTarget off labelsNat tgt = some tgt') :
    @ConstExpr.evalBranchTarget L tgt
        ⟨base + Int64.ofNat off, base + Int64.ofNat (off + 4)⟩ =
      @ConstExpr.evalBranchTarget dummy tgt'
        ⟨base + Int64.ofNat off, base + Int64.ofNat (off + 4)⟩ := by
  cases tgt with
  | int64 i =>
    simp only [normBranchTarget, Option.some.injEq] at h
    subst h
    rfl
  | label l =>
    simp only [normBranchTarget] at h
    cases hl : labelsNat l with
    | none => rw [hl] at h; cases h
    | some tgtPc =>
      rw [hl] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp only [ConstExpr.evalBranchTarget, ConstExpr.interp!]
      change L.label! l = base + Int64.ofNat off + Int64.ofInt ((tgtPc : Int) - off)
      rw [hlab l tgtPc hl]
      apply int64_eq_of_toBitVec_eq
      simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat', Int64.toBitVec_ofInt]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      omega
  | before_current_instruction | after_current_instruction | add _ _ | sub _ _
  | pg_hi21 _ | lo12 _ => simp [normBranchTarget] at h

private theorem getRegOrZr_low64_getLsbD (regs : Reg64s) (rx : XRegOrXzr) (w : RegWidth)
    (bit : Nat) (hbit : w = .W32 → bit < 32) :
    (regs.getRegOrZr (.low rx w : RegOrZr w)).getLsbD bit =
      (regs.getRegOrZr (.low rx .W64 : RegOrZr .W64)).getLsbD bit := by
  have h64 : (regs.getRegOrZr64 rx).take 64 = regs.getRegOrZr64 rx := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.take]
  simp only [Reg64s.getRegOrZr, RegOrZr.base, RegWidth.bits, MemWidth.bits]
  cases w
  · have h32 := hbit rfl
    simp [BitVec.take, h32, show bit < 64 by omega]
  · rw [h64]

/-! ## 2. Instruction Semantic Equivalence -/

private theorem tbz_bit_lt32_of_matches {dec : ArmXmlDecoded} {pcOff : Nat}
    {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat} {ins : _root_.Instr}
    (hm : ArmMatchesKraken dec ins pcOff labelsNat poolAddr) :
    (∀ {rt bit tgt}, ins = ⟨.W32, .TBZ rt bit tgt⟩ → bit < 32) ∧
    (∀ {rt bit tgt}, ins = ⟨.W32, .TBNZ rt bit tgt⟩ → bit < 32) := by
  constructor
  · intro rt bit tgt heq; subst heq; exact hm.2.2.1 rfl
  · intro rt bit tgt heq; subst heq; exact hm.2.2.1 rfl

/-- Executing an instruction `ins` under any label map `labels` agreeing with `labelsNat` at
`p = ⟨base + Int64.ofNat off, base + Int64.ofNat (off + 4)⟩` produces the exact same `Effects`
as executing its normalized canonical instruction `ins'` (`normInstr off labelsNat ins = some ins'`)
under an arbitrary `dummy` label map. -/
public theorem instr_interp_eq_of_normInstr
    {base : Int64} {off : Nat} {labelsNat : String → Option Nat}
    {L dummy : Labels}
    (hlab : ∀ sym tgt, labelsNat sym = some tgt → L.label! sym = base + Int64.ofNat tgt)
    {ins ins' : _root_.Instr}
    (hnorm : normInstr off labelsNat ins = some ins')
    (htbz : (∀ {rt bit tgt}, ins = ⟨.W32, .TBZ rt bit tgt⟩ → bit < 32) ∧
      (∀ {rt bit tgt}, ins = ⟨.W32, .TBNZ rt bit tgt⟩ → bit < 32))
    (s : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    let p : Std.Rco Int64 := ⟨base + Int64.ofNat off, base + Int64.ofNat (off + 4)⟩
    (@_root_.Instr.interp L ins s p next jmp) =
      (@_root_.Instr.interp dummy ins' s p next jmp) := by
  intro p
  rcases ins with ⟨w, op⟩
  cases op with
  | ADD_e rd rn rhs | ADDS_e rd rn rhs | SUB_e rd rn rhs | SUBS_e rd rn rhs =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases hrhs : normExtOrImmReg rhs with
    | none => rw [hrhs] at hnorm; cases hnorm
    | some rhs' =>
      rw [hrhs] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [extOrImmReg_interp_eq (L₁ := L) (L₂ := dummy) w s.regs p hrhs]
  | AND_i rd rn c | ORR_i rd rn c | EOR_i rd rn c | ANDS_i rd rn c =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases hc : normLogImmExpr w c with
    | none => rw [hc] at hnorm; cases hnorm
    | some c' =>
      rw [hc] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [logImm_bv_eq (L₁ := L) (L₂ := dummy) p w hc]
  | MOVN rd c sh | MOVZ rd c sh | MOVK rd c sh =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases hc : normConstExpr c with
    | none => rw [hc] at hnorm; cases hnorm
    | some c' =>
      rw [hc] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [constExpr_interp_eq_of_norm (L₁ := L) (L₂ := dummy) p hc]
  | SBFM _ _ _ _ | UBFM _ _ _ _ | EXTR _ _ _ _
  | ADD_s _ _ _ | ADDS_s _ _ _ | SUB_s _ _ _ | SUBS_s _ _ _
  | AND_s _ _ _ | ORR_s _ _ _ | ORN_s _ _ _ | EOR_s _ _ _ | ANDS_s _ _ _
  | ADCS _ _ _ | SBCS _ _ _ | CCMP_reg _ _ _ _ | CCMP_imm _ _ _ _ | CCMN_imm _ _ _ _
  | CSEL _ _ _ _ | CSINC _ _ _ _ | CSINV _ _ _ _ | CSNEG _ _ _ _
  | UDIV _ _ _ | SDIV _ _ _ | LSLV _ _ _ | LSRV _ _ _ | ASRV _ _ _ | RORV _ _ _
  | RBIT _ _ | REV16 _ _ | REV _ _ | CLZ _ _ | CLS _ _
  | MADD _ _ _ _ | MSUB _ _ _ _ | SMADDL _ _ _ _ | UMADDL _ _ _ _
  | SMULH _ _ _ | UMULH _ _ _
  | BR _ | BLR _ | RET _ =>
    dsimp only [normInstr] at hnorm
    simp only [Option.some.injEq] at hnorm
    subst hnorm
    rfl
  | NOP =>
    dsimp only [normInstr] at hnorm
    simp only [Option.some.injEq] at hnorm
    subst hnorm
    rfl
  | ADR dst tgt =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases ht : normBranchTarget off labelsNat tgt with
    | none => rw [ht] at hnorm; cases hnorm
    | some tgt' =>
      rw [ht] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      have hbt := @evalBranchTarget_eq base off labelsNat L dummy hlab tgt tgt' ht
      have h1 : ∀ (L₁ : Labels) (e : ConstExpr),
          (match e with
           | .int64 imm => BitVec.ofInt 64 (p.lower.toInt + imm.toInt)
           | _ => BitVec.ofInt 64 (@ConstExpr.interp! L₁ e p).toInt) =
          (@ConstExpr.evalBranchTarget L₁ e p).toBitVec := by
        intro L₁ e; cases e with
        | int64 imm =>
          simp only [ConstExpr.evalBranchTarget, Int64.toBitVec_add]
          apply BitVec.eq_of_toNat_eq
          have hl : p.lower.toBitVec.toInt = p.lower.toInt := rfl
          have hi : imm.toBitVec.toInt = imm.toInt := rfl
          simp only [BitVec.toNat_ofInt, BitVec.toNat_add]
          have h1 := p.lower.toBitVec.isLt
          have h2 := imm.toBitVec.isLt
          rw [← hl, ← hi, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
          split <;> split <;> omega
        | _ =>
          simp only [ConstExpr.evalBranchTarget]
          change BitVec.ofInt 64 (@ConstExpr.interp! L₁ _ p).toBitVec.toInt = _
          exact BitVec.ofInt_toInt
      dsimp only [_root_.Instr.interp, Operation.interp]
      congr 1; funext _; congr 1
      exact (h1 L tgt).trans ((congrArg Int64.toBitVec hbt).trans (h1 dummy tgt').symm)
  | ADRP dst tgt =>
    cases tgt with
    | int64 i =>
      dsimp only [normInstr] at hnorm
      simp only [Option.some.injEq] at hnorm
      subst hnorm
      rfl
    | label _ | before_current_instruction | after_current_instruction | add _ _ | sub _ _
    | pg_hi21 _ | lo12 _ =>
      dsimp only [normInstr] at hnorm; cases hnorm
  | B tgt =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases ht : normBranchTarget off labelsNat tgt with
    | none => rw [ht] at hnorm; cases hnorm
    | some tgt' =>
      rw [ht] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [evalBranchTarget_eq hlab ht]
  | BL tgt =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases ht : normBranchTarget off labelsNat tgt with
    | none => rw [ht] at hnorm; cases hnorm
    | some tgt' =>
      rw [ht] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [evalBranchTarget_eq hlab ht]
  | B_cond cc tgt =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases ht : normBranchTarget off labelsNat tgt with
    | none => rw [ht] at hnorm; cases hnorm
    | some tgt' =>
      rw [ht] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [evalBranchTarget_eq hlab ht]
  | CBZ rt tgt | CBNZ rt tgt =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases ht : normBranchTarget off labelsNat tgt with
    | none => rw [ht] at hnorm; cases hnorm
    | some tgt' =>
      rw [ht] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [evalBranchTarget_eq hlab ht]
  | TBZ rt bit tgt =>
    dsimp only [normInstr] at hnorm
    cases ht : normBranchTarget off labelsNat tgt with
    | none => rw [ht] at hnorm; cases hnorm
    | some tgt' =>
      rw [ht] at hnorm; injection hnorm with hi; subst hi
      rcases rt with ⟨rx, _⟩
      have hbit : w = .W32 → bit < 32 := fun hw => by subst hw; exact htbz.1 rfl
      dsimp only [_root_.Instr.interp, Operation.interp, RegOrZr.base]
      rw [getRegOrZr_low64_getLsbD s.regs rx w bit hbit,
        @evalBranchTarget_eq base off labelsNat L dummy hlab tgt tgt' ht]
  | TBNZ rt bit tgt =>
    dsimp only [normInstr] at hnorm
    cases ht : normBranchTarget off labelsNat tgt with
    | none => rw [ht] at hnorm; cases hnorm
    | some tgt' =>
      rw [ht] at hnorm; injection hnorm with hi; subst hi
      rcases rt with ⟨rx, _⟩
      have hbit : w = .W32 → bit < 32 := fun hw => by subst hw; exact htbz.2 rfl
      dsimp only [_root_.Instr.interp, Operation.interp, RegOrZr.base]
      rw [getRegOrZr_low64_getLsbD s.regs rx w bit hbit,
        @evalBranchTarget_eq base off labelsNat L dummy hlab tgt tgt' ht]
  | LDR rt src =>
    cases src with
    | addr a =>
      dsimp only [normInstr, bind, Option.bind] at hnorm
      cases ha : normAddrExpr a with
      | none => rw [ha] at hnorm; cases hnorm
      | some a' =>
        rw [ha] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
        dsimp only [_root_.Instr.interp, Operation.interp, AddrOrLit.interpLoad]
        rw [addrExpr_interpLoad_eq s p ha]
    | lit l =>
      dsimp only [normInstr, bind, Option.bind] at hnorm
      cases hl : normLiteral l with
      | none => rw [hl] at hnorm; cases hnorm
      | some l' =>
        rw [hl] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
        dsimp only [_root_.Instr.interp, Operation.interp, AddrOrLit.interpLoad]
        rw [literal_interpLoad_eq s p hl]
  | LDRSW rt src =>
    cases src with
    | addr a =>
      dsimp only [normInstr, bind, Option.bind] at hnorm
      cases ha : normAddrExpr a with
      | none => rw [ha] at hnorm; cases hnorm
      | some a' =>
        rw [ha] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
        dsimp only [_root_.Instr.interp, Operation.interp, AddrOrLit.interpLoad]
        rw [addrExpr_interpLoad_eq s p ha]
    | lit l =>
      dsimp only [normInstr, bind, Option.bind] at hnorm
      cases hl : normLiteral l with
      | none => rw [hl] at hnorm; cases hnorm
      | some l' =>
        rw [hl] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
        dsimp only [_root_.Instr.interp, Operation.interp, AddrOrLit.interpLoad]
        rw [literal_interpLoad_eq s p hl]
  | STR rt a | STRB rt a | STRH rt a =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases ha : normAddrExpr a with
    | none => rw [ha] at hnorm; cases hnorm
    | some a' =>
      rw [ha] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [addrExpr_interpStore_eq s p ha]
  | LDRB rt a | LDRSB rt a | LDRH rt a | LDRSH rt a =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases ha : normAddrExpr a with
    | none => rw [ha] at hnorm; cases hnorm
    | some a' =>
      rw [ha] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [addrExpr_interpLoad_eq s p ha]
  | LDP rt1 rt2 a | STP rt1 rt2 a =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases ha : normAddrExpr a with
    | none => rw [ha] at hnorm; cases hnorm
    | some a' =>
      rw [ha] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      obtain ⟨hb, hev⟩ := addrExpr_eval_eq (L₁ := L) (L₂ := dummy) s p ha
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [addrExpr_checkSP_eq s hb]
      congr 1; funext _; rw [hev]
  | PRFM prfop a =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases ha : normAddrExpr a with
    | none => rw [ha] at hnorm; cases hnorm
    | some a' =>
      rw [ha] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      rfl
  | LDUR rt u | LDURB rt u | LDURSB rt u | LDURH rt u | LDURSH rt u | LDURSW rt u =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases hu : normUnscaledAddrExpr u with
    | none => rw [hu] at hnorm; cases hnorm
    | some u' =>
      rw [hu] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [unscaledAddrExpr_interpLoad_eq s p hu]
  | STUR rt u | STURB rt u | STURH rt u =>
    dsimp only [normInstr, bind, Option.bind] at hnorm
    cases hu : normUnscaledAddrExpr u with
    | none => rw [hu] at hnorm; cases hnorm
    | some u' =>
      rw [hu] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
      dsimp only [_root_.Instr.interp, Operation.interp]
      rw [unscaledAddrExpr_interpStore_eq s p hu]
  | NEON nop =>
    cases nop with
    | VLDR mw vt a =>
      dsimp only [normInstr, normNeonOp, bind, Option.bind] at hnorm
      cases ha : normAddrExpr a with
      | none => rw [ha] at hnorm; cases hnorm
      | some a' =>
        rw [ha] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
        cases mw <;> (
          dsimp only [_root_.Instr.interp, Operation.interp, NeonOp.interp]
          rw [addrExpr_interpLoad_eq s p ha])
    | VSTR mw vt a =>
      dsimp only [normInstr, normNeonOp, bind, Option.bind] at hnorm
      cases ha : normAddrExpr a with
      | none => rw [ha] at hnorm; cases hnorm
      | some a' =>
        rw [ha] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
        cases mw <;> (
          dsimp only [_root_.Instr.interp, Operation.interp, NeonOp.interp]
          rw [addrExpr_interpStore_eq s p ha])
    | VLDUR mw vt u =>
      dsimp only [normInstr, normNeonOp, bind, Option.bind] at hnorm
      cases hu : normUnscaledAddrExpr u with
      | none => rw [hu] at hnorm; cases hnorm
      | some u' =>
        rw [hu] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
        cases mw <;> (
          dsimp only [_root_.Instr.interp, Operation.interp, NeonOp.interp]
          rw [unscaledAddrExpr_interpLoad_eq s p hu])
    | VSTUR mw vt u =>
      dsimp only [normInstr, normNeonOp, bind, Option.bind] at hnorm
      cases hu : normUnscaledAddrExpr u with
      | none => rw [hu] at hnorm; cases hnorm
      | some u' =>
        rw [hu] at hnorm; dsimp only at hnorm; injection hnorm with hi; subst hi
        cases mw <;> (
          dsimp only [_root_.Instr.interp, Operation.interp, NeonOp.interp]
          rw [unscaledAddrExpr_interpStore_eq s p hu])
    | VADD _ _ _ _ | VSUB _ _ _ _ | VBIT2 _ _ _ _ | VMVN _ _ | SHL_I _ _ _ _ | USHR_I _ _ _ _
    | FMOV_D_X _ _ | FMOV_X_D _ _ | INS_D1_X _ _ | UMOV_W_S _ _ _ | UMOV_X_D1 _ _
    | ZIP1_2D _ _ _ | EXT_16B _ _ _ _ | BSL_16B _ _ _ =>
      dsimp only [normInstr, normNeonOp, bind, Option.bind] at hnorm
      simp only [Option.some.injEq] at hnorm
      subst hnorm
      rfl
  | LDPSW _ _ _ | ADC _ _ _ | SBC _ _ _ | SMSUBL _ _ _ _
  | UMSUBL _ _ _ _ | BIC_s _ _ _ | EON_s _ _ _ | BICS_s _ _ _ | BFM _ _ _ _ | REV32 _ _
  | CCMN_reg _ _ _ _ =>
    dsimp only [normInstr] at hnorm
    cases hnorm

/-- Any instruction witnessing `ArmXmlKrakenDecodeRel` at `[off, off + 4)` in a sound image
decodes constructively via `decodeWord (readU32LE text off)` and `decodeToKraken text off` to a
Kraken instruction with identical `Instr.interp` semantics under any `dummy` label map. -/
public theorem instr_interp_eq_of_decodeRel
    {base : Int64} {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {text : ByteArray} (hpool : Arm64PoolSound text poolAddr) (hsz : text.size < 2 ^ 63)
    {off : Nat} (hoff : off + 4 ≤ text.size) {tail : List UInt8}
    {sz : Nat} {ins : _root_.Instr} {L dummy : Labels}
    (hno : noLitAddrInstr ins = true)
    (hrel : ArmXmlKrakenDecodeRel base labelsNat poolAddr
      ((text.extract off (off + 4)).data.toList ++ tail) sz ins (base + Int64.ofNat off) L.label!)
    (s : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    sz = 4 ∧ ∃ dec ins',
      decodeWord (readU32LE text off) = some dec ∧
      decodeToKraken text off dec = some ins' ∧
      let p : Std.Rco Int64 := ⟨base + Int64.ofNat off, base + Int64.ofNat (off + 4)⟩
      (@_root_.Instr.interp L ins s p next jmp) =
        (@_root_.Instr.interp dummy ins' s p next jmp) := by
  have hrelCopy := hrel
  rcases hrel with ⟨_, _, _, _, _, _, _, hlab, hm⟩
  obtain ⟨hsz, dec, hdec, hnormEq, ins', hins'⟩ :=
    decodeToKraken_of_decodeRel hpool hsz hoff hno hrelCopy
  have hnorm : normInstr off labelsNat ins = some ins' := hnormEq.trans hins'
  refine ⟨hsz, dec, ins', hdec, hins', ?_⟩
  exact instr_interp_eq_of_normInstr hlab hnorm (tbz_bit_lt32_of_matches hm) s next jmp

end LeanQbe.T.Arm64.Native
