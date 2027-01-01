module

public import LeanQbe.T.Arm64.Isel
public import LeanQbe.T.Arm64.IselLemmas31
import LeanQbe.T.Arm64.IselLemmas30
import Kraken.AArch64.Parser

/-!
# AArch64 Wave 6.2-B `CCMP`/`CCMN` & `CSNEG` Proofs + `ParserChecks` (`Arm64.IselCcmpLemmas`)

Weakest-precondition specifications and label-cleanliness theorems for `armCcmp` and
`armSelectNeg`, plus kernel `rfl` `ParserChecks` against `Kraken.AArch64.Parser`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-! ## 1. `armNzcvTrue` / `armNzcvFalse` and `armCcmp` specification -/

@[grind =] theorem armNzcvTrue_interp (c : ArmCond) :
    c.interp (StatusFlags.ofNat (armNzcvTrue c)) = true := by
  cases c <;> decide

@[grind =] theorem armNzcvFalse_interp (c : ArmCond) :
    c.interp (StatusFlags.ofNat (armNzcvFalse c)) = false := by
  cases c <;> decide

private theorem armCcmp_finish_status (w : RegWidth) (prevCond : ArmCond) (isOr : Bool)
    (co : CmpOp) (vx vb : BitVec w.bits) (s : MachineData) :
    let dstCond := armCmpCond co
    let ccExec := if isOr then armNegCond prevCond else prevCond
    let nzcv := if isOr then armNzcvTrue dstCond else armNzcvFalse dstCond
    dstCond.interp (if ccExec.interp s.status then StatusFlags.subs (vx - vb) vx vb
      else StatusFlags.ofNat nzcv) =
      (if isOr then prevCond.interp s.status || co.evalBits vx vb
       else prevCond.interp s.status && co.evalBits vx vb) := by
  have hn : w.bits = 32 ∨ w.bits = 64 := by cases w <;> simp [RegWidth.bits, MemWidth.bits]
  have hexec : (if isOr then armNegCond prevCond else prevCond).interp s.status =
      if isOr then !prevCond.interp s.status else prevCond.interp s.status := by
    cases isOr <;> simp [armNegCond_interp]
  dsimp only; rw [hexec]
  cases isOr <;> cases hprev : prevCond.interp s.status <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and,
      armNzcvTrue_interp, armNzcvFalse_interp]
  · exact armCmpCond_subs hn co vx vb
  · exact armCmpCond_subs hn co vx vb

private theorem armCcmp_reg_wp [Host] (w : RegWidth) (prevCond : ArmCond) (isOr : Bool)
    (co : CmpOp) (rx rb : XReg) {vx vb : BitVec w.bits} {s : MachineData}
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth w.bits = vx)
    (hrb : (s.regs.getXReg rb).toBitVec.setWidth w.bits = vb) :
    let ccExec := if isOr then armNegCond prevCond else prevCond
    let nzcv := if isOr then armNzcvTrue (armCmpCond co) else armNzcvFalse (armCmpCond co)
    _root_.Program.wp (emitClean [armIselInsI (.CCMP_reg (zr rx w) (zr rb w) nzcv ccExec.toKraken)])
      (fun s' =>
        (armCmpCond co).interp s'.status =
          (if isOr then prevCond.interp s.status || co.evalBits vx vb
           else prevCond.interp s.status && co.evalBits vx vb) ∧
        s'.dmem = s.dmem ∧ armMach.Frame armCondReads s s' armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  let ccExec := if isOr then armNegCond prevCond else prevCond
  let nzcv := if isOr then armNzcvTrue (armCmpCond co) else armNzcvFalse (armCmpCond co)
  dsimp only; rw [emitClean_cons, emitClean_nil]
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = { s with
      status := if ccExec.interp s.status then StatusFlags.subs (vx - vb) vx vb
                else StatusFlags.ofNat nzcv })
    fun {_} p next jmp Q hk => by
      simp only [t_step_simp, getRegOrZr_zr, hrx, hrb]; exact hk _ rfl)
    (fun s' hs' => by
      subst hs'
      exact ⟨armCcmp_finish_status w prevCond isOr co vx vb s, rfl, armFrame_nzcv fun _ _ => rfl⟩)

private theorem armCcmp_imm_wp [Host] (w : RegWidth) (prevCond : ArmCond) (isOr : Bool)
    (co : CmpOp) (rx : XReg) (cb : BitVec w.bits) {vx : BitVec w.bits} {ins_ : List Instr}
    {s : MachineData}
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth w.bits = vx)
    (hi : armCcmpImmIns? w rx cb
        (if isOr then armNzcvTrue (armCmpCond co) else armNzcvFalse (armCmpCond co))
        (if isOr then armNegCond prevCond else prevCond) = some ins_) :
    _root_.Program.wp (emitClean ins_)
      (fun s' =>
        (armCmpCond co).interp s'.status =
          (if isOr then prevCond.interp s.status || co.evalBits vx cb
           else prevCond.interp s.status && co.evalBits vx cb) ∧
        s'.dmem = s.dmem ∧ armMach.Frame armCondReads s s' armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  let ccExec := if isOr then armNegCond prevCond else prevCond
  let nzcv := if isOr then armNzcvTrue (armCmpCond co) else armNzcvFalse (armCmpCond co)
  have hle32 : 32 ≤ w.bits := by cases w <;> decide
  have hle64 : w.bits ≤ 64 := by cases w <;> decide
  dsimp only [armCcmpImmIns?] at hi
  cases h5 : armCcmpImm5? w rx cb nzcv ccExec with
  | some ins1 =>
    rw [h5] at hi; cases Option.some.inj hi
    rw [emitClean_cons, emitClean_nil]
    dsimp only [armCcmpImm5?] at h5
    by_cases hlt : Nat.blt cb.toNat 32 = true
    · simp only [hlt, ↓reduceIte] at h5; cases Option.some.inj h5
      refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = { s with
          status := if ccExec.interp s.status then StatusFlags.subs (vx - cb) vx cb
                    else StatusFlags.ofNat nzcv })
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp, getRegOrZr_zr, hrx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          exact hk _ rfl)
        (fun s' hs' => by
          subst hs'
          exact ⟨armCcmp_finish_status w prevCond isOr co vx cb s, rfl,
            armFrame_nzcv fun _ _ => rfl⟩)
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h5
      by_cases hand : (cb != 0#w.bits && Nat.blt (-cb).toNat 32) = true
      · simp only [hand, ↓reduceIte] at h5; cases Option.some.inj h5
        simp only [Bool.and_eq_true, bne_iff_ne, Nat.blt_eq] at hand
        have hlt2 : (-cb).toNat < 16777216 := Nat.lt_trans hand.2 (by decide)
        have hncb0 : -cb ≠ 0#w.bits := fun h => hand.1 (by simpa using congrArg (- ·) h)
        have hadds : StatusFlags.adds (vx + (-cb)) vx (-cb) = StatusFlags.subs (vx - cb) vx cb := by
          rw [adds_eq_subs_neg hle32 vx (-cb) hncb0 hlt2, BitVec.neg_neg]
        refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = { s with
            status := if ccExec.interp s.status then StatusFlags.subs (vx - cb) vx cb
                      else StatusFlags.ofNat nzcv })
          fun {_} p next jmp Q hk => by
            simp only [t_step_simp, getRegOrZr_zr, hrx, BitVec.ofNat_toNat, BitVec.setWidth_eq,
              hadds]
            exact hk _ rfl)
          (fun s' hs' => by
            subst hs'
            exact ⟨armCcmp_finish_status w prevCond isOr co vx cb s, rfl,
              armFrame_nzcv fun _ _ => rfl⟩)
      · simp only [hand, Bool.false_eq_true, ↓reduceIte] at h5; cases h5
  | none =>
    rw [h5] at hi; dsimp only at hi
    by_cases hrx17 : (rx == .X17) = true
    · simp only [hrx17, ↓reduceIte] at hi; cases hi
    · simp only [hrx17, Bool.false_eq_true, ↓reduceIte] at hi; cases Option.some.inj hi
      have hne17 : rx ≠ .X17 := fun e => hrx17 (by subst e; rfl)
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armMovImm_wp .X17 (cb.setWidth 64) s) ?_
      rintro _ rfl
      have hrx1 :
          ((wr s .X17 (cb.setWidth 64)).regs.getXReg rx).toBitVec.setWidth w.bits = vx := by
        rw [wr, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne17.symm]; exact hrx
      have h17 :
          ((wr s .X17 (cb.setWidth 64)).regs.getXReg .X17).toBitVec.setWidth w.bits = cb := by
        rw [wr, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
          BitVec.setWidth_setWidth_of_le _ hle64, BitVec.setWidth_eq]
      refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = { wr s .X17 (cb.setWidth 64) with
          status := if ccExec.interp s.status then StatusFlags.subs (vx - cb) vx cb
                    else StatusFlags.ofNat nzcv })
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp, getRegOrZr_zr, hrx1, h17]; exact hk _ rfl)
        (fun s' hs' => by
          subst hs'
          exact ⟨armCcmp_finish_status w prevCond isOr co vx cb s, rfl,
            armFrame_nzcv fun r hr =>
              get_wr_of_ne s .X17 (cb.setWidth 64) r fun e => hr (e ▸ x17_mem_scratch)⟩)

private theorem if_not_true_eq {α : Type} {a b : α} :
    (if (!true) = true then a else b) = b := rfl

private theorem armCcmpIns_eq_some {prevCond : ArmCond} {isOr : Bool} {co : CmpOp} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {dstCond : ArmCond} {ci : List Instr}
    {clob : FlagMask}
    (hci : armCcmpIns prevCond isOr co n pa pb = some (dstCond, ci, clob)) :
    (n = 32 ∨ n = 64) ∧ clob = maskNZCV ∧
    let w := armWidthOf n
    let ccExec := if isOr then armNegCond prevCond else prevCond
    ((∃ ra rb, pa = .gpr (.reg ra) ∧ pb = .gpr (.reg rb) ∧ dstCond = armCmpCond co ∧
        ci = [armIselInsI (.CCMP_reg (zr ra w) (zr rb w)
          (if isOr then armNzcvTrue (armCmpCond co) else armNzcvFalse (armCmpCond co))
          ccExec.toKraken)]) ∨
     (∃ ra cb, pa = .gpr (.reg ra) ∧ pb = .imm cb ∧ dstCond = armCmpCond co ∧
        armCcmpImmIns? w ra cb
          (if isOr then armNzcvTrue (armCmpCond co) else armNzcvFalse (armCmpCond co))
          ccExec = some ci) ∨
     (∃ ca rb, pa = .imm ca ∧ pb = .gpr (.reg rb) ∧ dstCond = armCmpCond co.swap ∧
        armCcmpImmIns? w rb ca
          (if isOr then armNzcvTrue (armCmpCond co.swap) else armNzcvFalse (armCmpCond co.swap))
          ccExec = some ci)) := by
  dsimp only [armCcmpIns] at hci
  cases hbw : (n == 32 || n == 64)
  · rw [hbw] at hci; cases hci
  · rw [hbw, if_not_true_eq] at hci
    have hn : n = 32 ∨ n = 64 := by simpa [Bool.or_eq_true, beq_iff_eq] using hbw
    cases pa with
    | vec v => exact v.elim
    | gpr r1 => cases r1 with
      | SP => cases pb <;> cases hci
      | reg ra => cases pb with
        | vec v => exact v.elim
        | gpr r2 => cases r2 with
          | SP => cases hci
          | reg rb =>
            rcases Option.some.inj hci with ⟨rfl, rfl, rfl⟩
            exact ⟨hn, rfl, Or.inl ⟨ra, rb, rfl, rfl, rfl, rfl⟩⟩
        | imm cb =>
          rcases Option.map_eq_some_iff.mp hci with ⟨ins_, hi, hprod'⟩
          rcases Prod.mk.inj hprod' with ⟨rfl, hprod2'⟩
          rcases Prod.mk.inj hprod2' with ⟨rfl, rfl⟩
          exact ⟨hn, rfl, Or.inr (Or.inl ⟨ra, cb, rfl, rfl, rfl, hi⟩)⟩
    | imm ca => cases pb with
      | vec v => exact v.elim
      | imm _ => cases hci
      | gpr r2 => cases r2 with
        | SP => cases hci
        | reg rb =>
          rcases Option.map_eq_some_iff.mp hci with ⟨ins_, hi, hprod'⟩
          rcases Prod.mk.inj hprod' with ⟨rfl, hprod2'⟩
          rcases Prod.mk.inj hprod2' with ⟨rfl, rfl⟩
          exact ⟨hn, rfl, Or.inr (Or.inr ⟨ca, rb, rfl, rfl, rfl, hi⟩)⟩

theorem armCcmp_spec {h : Host} {k : Nat}
    {prevCond : ArmCond} {isOr : Bool} {co : CmpOp} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {dstCond : ArmCond}
    {c : List Directive} {clob : FlagMask} {va vb : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armCcmp prevCond isOr co n pa pb = some (dstCond, c, clob))
    (hpa : armMach.PArgHolds s (.bits n) pa va)
    (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    armMach.FallsTo armCondReads h k c armScratch [] clob s
      (fun s' =>
        armMach.evalCond s' dstCond =
          (if isOr then armMach.evalCond s prevCond || co.evalBits va vb
           else armMach.evalCond s prevCond && co.evalBits va vb) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  rcases Option.map_eq_some_iff.mp hc_in with ⟨⟨dst', ci, cl'⟩, hci, hprod⟩
  rcases Prod.mk.inj hprod with ⟨rfl, hprod2⟩
  rcases Prod.mk.inj hprod2 with ⟨rfl, rfl⟩
  rcases armCcmpIns_eq_some hci with ⟨hn, rfl, hcases⟩
  have hrw : ∃ rw : RegWidth, n = rw.bits ∧ armWidthOf n = rw := by
    rcases hn with rfl | rfl
    · exact ⟨.W32, rfl, rfl⟩
    · exact ⟨.W64, rfl, rfl⟩
  rcases hrw with ⟨rw, rfl, hrwEq⟩
  dsimp only at hcases; rw [hrwEq] at hcases
  rcases hcases with ⟨ra, rb, rfl, rfl, rfl, rfl⟩ | ⟨ra, cb, rfl, rfl, rfl, hi⟩ |
    ⟨ca, rb, rfl, rfl, rfl, hi⟩
  · exact armFallsTo_of_wp (armWp_mono (armCcmp_reg_wp rw prevCond isOr co ra rb hpa.2 hpb.2)
      fun _ hs => ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩)
  · have hcb : cb = vb := hpb; subst hcb
    exact armFallsTo_of_wp (armWp_mono (armCcmp_imm_wp rw prevCond isOr co ra cb hpa.2 hi)
      fun _ hs => ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩)
  · have hca : ca = va := hpa; subst hca
    have hwp := armCcmp_imm_wp rw prevCond isOr co.swap rb ca hpb.2 hi
    rw [CmpOp.swap_evalBits] at hwp
    exact armFallsTo_of_wp (armWp_mono hwp fun _ hs => ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩)

theorem armCcmp_noLab {prevCond : ArmCond} {isOr : Bool} {co : CmpOp} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {dstCond : ArmCond}
    {c : List Directive} {clob : FlagMask}
    (hc : armCcmp prevCond isOr co n pa pb = some (dstCond, c, clob)) (lab : Sym) :
    Kraken.Directive.label lab ∉ c := by
  rcases Option.map_eq_some_iff.mp hc with ⟨⟨_, ci, _⟩, _, hprod⟩
  simp only [Prod.mk.injEq] at hprod; rcases hprod with ⟨_, rfl, _⟩
  exact emitClean_noLab ci lab

/-! ## 2. `armSelectNeg` specification -/

private theorem armSelectNeg_gprHoldsZ {n : Nat} {vc negFirst : Bool} {vx : BitVec n}
    {d x : XReg} {cond : ArmCond} (s : MachineData) (hn : n ∈ [8, 16, 32, 64])
    (hx : (s.regs.getXReg x).toBitVec.setWidth n = vx)
    (hcnd : cond.interp s.status = if negFirst then !vc else vc) :
    let res : BitVec n :=
      if vc then (if negFirst then -vx else vx) else (if negFirst then vx else -vx)
    GprHoldsZ (armMach.getGpr (wr s d ((if cond.interp s.status
      then s.regs.getRegOrZr (.low (.reg x) (armWidthOf n))
      else -s.regs.getRegOrZr (.low (.reg x) (armWidthOf n))).setWidth 64)) (.reg d)) n res := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have hxw : (s.regs.getRegOrZr (.low (.reg x) (armWidthOf n))).setWidth n = vx := by
    rw [getRegOrZr_zr, BitVec.setWidth_setWidth_of_le _ hnw, hx]
  refine ⟨⟨hn64, ?_⟩, ?_⟩
  · simp only [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, hcnd]
    cases negFirst <;> cases vc <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
      first | exact hxw | rw [BitVec.setWidth_neg_of_le hnw, hxw]
  · intro hn32; subst hn32
    dsimp only [armMach]
    rw [get_wr_same, show armWidthOf 32 = .W32 from rfl, hcnd, getRegOrZr_zr, hx]
    cases negFirst <;> cases vc <;> rfl

private theorem armSelectNeg_wp [Host] {n : Nat}
    (pc : PArg Reg Empty ArmCond .bool) (rx : Reg) (negFirst : Bool) (rd : Reg)
    {vc : Bool} {vx : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armSelectNegIns n pc rx negFirst rd = some (c, clob))
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hrx : GprHolds (armMach.getGpr s rx) (.bits n) vx) :
    let res : BitVec n :=
      if vc then (if negFirst then -vx else vx) else (if negFirst then vx else -vx)
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' rd) n res ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (rd :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only [armSelectNegIns] at hc
  cases hwok : ([8, 16, 32, 64].contains n)
  · rw [hwok] at hc; cases hc
  · rw [hwok, if_not_true_eq] at hc
    have hn : n ∈ [8, 16, 32, 64] := by simpa [List.contains_eq_mem] using hwok
    have hn64 := mem_armWidths_le_64 hn
    have hnw := mem_armWidths_le_armWidth hn
    cases rx with
    | SP => cases hc
    | reg x =>
      cases rd with
      | SP => cases hc
      | reg d =>
        dsimp only [Bind.bind, Option.bind] at hc
        have hx : (s.regs.getXReg x).toBitVec.setWidth n = vx := hrx.2
        cases pc with
        | vec v => exact v.elim
        | imm b =>
          have hb : b = vc := hpc; subst hb
          by_cases hneg : (if b then negFirst else !negFirst) = true
          · simp only [hneg, ↓reduceIte] at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
            rw [emitClean_cons, emitClean_nil]
            have hres : (if b then (if negFirst then -vx else vx)
                else (if negFirst then vx else -vx)) = -vx := by
              cases b <;> cases negFirst <;> first | rfl | cases hneg
            rw [hres]
            exact armWrDst_of_eq hn64 d (armSubNegDir_wp (armWidthOf n) d x s)
              (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_neg_of_le hnw,
                BitVec.setWidth_setWidth_of_le _ hnw, hx])
              (fun hn32 => by
                subst hn32; rw [show armWidthOf 32 = .W32 from rfl, RegWidth.bits, hx])
          · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hc
            rcases Option.some.inj hc with ⟨rfl, rfl⟩
            rw [emitClean_cons, emitClean_nil]
            have hres : (if b then (if negFirst then -vx else vx)
                else (if negFirst then vx else -vx)) = vx := by
              cases b <;> cases negFirst <;> first | rfl | exact absurd rfl hneg
            rw [hres]
            exact armWrDst_of_eq hn64 d (armMovRegDir_wp (armWidthOf n) d x s)
              (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw,
                hx])
              (fun hn32 => by
                subst hn32; rw [show armWidthOf 32 = .W32 from rfl, RegWidth.bits, hx])
        | flag cond =>
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          rw [emitClean_cons, emitClean_nil]
          have hpc' : cond.interp s.status = vc := hpc
          have hcnd : (if negFirst then armNegCond cond else cond).interp s.status =
              if negFirst then !vc else vc := by cases negFirst <;> simp [armNegCond_interp, hpc']
          refine armWp_mono (armCsnegDir_wp (armWidthOf n) d (.reg x) (.reg x)
            (if negFirst then armNegCond cond else cond) s) ?_
          rintro _ rfl
          exact ⟨armSelectNeg_gprHoldsZ s hn hx hcnd, rfl, frame_wr d _ List.mem_cons_self maskNone⟩
        | gpr rc => cases rc with
          | SP => cases hc
          | reg rc =>
            rcases Option.some.inj hc with ⟨rfl, rfl⟩
            have hrc : (s.regs.getXReg rc).toBitVec.setWidth 8 = BitVec.ofNat 8 vc.toNat := hpc
            let st1 := StatusFlags.from_result
              ((s.regs.getXReg rc).toBitVec.setWidth 32 &&& 1#32) { c := false, v := false }
            rw [emitClean_cons]
            refine armWp_cons (armDirFallsTo_wp (Q := fun s' => s' = { s with status := st1 })
              fun {_} p next jmp Q hk => by
                simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_one, RegWidth.bits,
                  MemWidth.bits]
                exact hk _ rfl) ?_
            rintro _ rfl; rw [emitClean_cons, emitClean_nil]
            have hne1 : ArmCond.ne.interp st1 = vc := ne_of_tstBit0 hrc
            have hcnd : (if negFirst then armNegCond .ne else .ne).interp st1 =
                if negFirst then !vc else vc := by cases negFirst <;> simp [armNegCond_interp, hne1]
            refine armWp_mono (armCsnegDir_wp (armWidthOf n) d (.reg x) (.reg x)
                (if negFirst then armNegCond .ne else .ne) { s with status := st1 }) ?_
            rintro _ rfl
            exact ⟨armSelectNeg_gprHoldsZ { s with status := st1 } hn hx hcnd, rfl,
              armFrame_nzcv fun r hr =>
                get_wr_of_ne { s with status := st1 } d _ r fun e => hr (e ▸ List.mem_cons_self)⟩

theorem armSelectNeg_spec {h : Host} {k : Nat}
    {n : Nat} {pc : PArg Reg Empty ArmCond .bool} {rx : Reg} {negFirst : Bool} {rd : Reg}
    {c : List Directive} {clob : FlagMask} {vc : Bool} {vx : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armSelectNeg n pc rx negFirst rd = some (c, clob))
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hrx : GprHolds (armMach.getGpr s rx) (.bits n) vx) :
    let res : BitVec n :=
      if vc then (if negFirst then -vx else vx) else (if negFirst then vx else -vx)
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits n) res ∧
        (n = 32 → true = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  exact armFallsTo_of_wp (armWp_mono (armSelectNeg_wp pc rx negFirst rd hc hpc hrx)
    fun _ hs => ⟨⟨hs.1.holds, fun hn32 _ => hs.1.2 hn32, hs.2.1⟩, hs.2.2⟩)

theorem armSelectNeg_noLab {n : Nat} {pc : PArg Reg Empty ArmCond .bool} {rx : Reg}
    {negFirst : Bool} {rd : Reg} {c : List Directive} {clob : FlagMask}
    (hc : armSelectNeg n pc rx negFirst rd = some (c, clob)) (lab : Sym) :
    Kraken.Directive.label lab ∉ c := emitCleanPair_noLab hc lab

/-! ## 3. Kernel `rfl` `ParserChecks` against `Kraken.AArch64.Parser` -/

section ParserChecks
open Kraken.AArch64.Parser

theorem parser_moves_branches_rfl :
    ⸨prog|
      adds xzr, xzr, xzr
      mov x0, x1
      add sp, x0, #0
      csinc x0, xzr, xzr, ne
      mov x16, sp
      tbnz w16, #0, L_tgt
      tbz w0, #0, L_tgt
      b L_tgt
      b.eq L_tgt
    ⸩ =
      armGpr.clearFlags ++ armGpr.mov (.reg .X0) (.reg .X1) ++ armGpr.mov .SP (.reg .X0) ++
        armGpr.setcc (.reg .X0) .eq ++ (armGpr.jnzGpr .SP "L_tgt").1 ++
        (armJnzGprInv (.reg .X0) true "L_tgt").1 ++
        armGpr.jmp "L_tgt" ++ armGpr.jcc .eq "L_tgt" := rfl

theorem parser_mem_sp_flag_rfl :
    ⸨prog|
      add x16, sp, #8
      ldr x0, [x16]
      csinc x17, xzr, xzr, ne
      add x16, sp, #16
      strb w17, [x16]
    ⸩ =
      (armGpr.load i64 (.reg .X0) (.baseDisp .SP 8)).elim [] Prod.fst ++
      (armGpr.store .bool (.flag .eq) (.baseDisp .SP 16)).elim [] Prod.fst := rfl

theorem parser_ops_rfl :
    ⸨prog|
      sdiv w0, w1, w2
      udiv w17, w1, w2
      msub w0, w17, w2, w1
      rev16 w0, w1
      rbit x0, x1
      clz x0, x0
      ands wzr, w3, #1
      csel x0, x1, x2, ne
      adcs x0, x1, x2
      csinc x4, xzr, xzr, cc
      sbcs w0, w1, w2
      smaddl x0, w1, w2, xzr
      ubfm x3, x0, #32, #63
      extr x0, x1, x2, #7
    ⸩ =
      (armGpr.op (.sdiv0 32) (.gpr (.reg .X1), .gpr (.reg .X2), ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.urem 32) (.gpr (.reg .X1), .gpr (.reg .X2), ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.bswap i16) (.gpr (.reg .X1), ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.ctz 64) (.gpr (.reg .X1), ()) (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.select i64) (.gpr (.reg .X3), .gpr (.reg .X1), .gpr (.reg .X2), ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.addc 64) (.gpr (.reg .X1), .gpr (.reg .X2), .flag .cs, ())
        (.gpr (.reg .X0), .gpr (.reg .X4), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.subb 32) (.gpr (.reg .X1), .gpr (.reg .X2), .flag .cc, ())
        (.gpr (.reg .X0), .flag .cc, ()) .default).elim [] Prod.fst ++
      (armGpr.op (.smulw 32) (.gpr (.reg .X1), .gpr (.reg .X2), ())
        (.gpr (.reg .X0), .gpr (.reg .X3), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.fshr 64) (.gpr (.reg .X1), .gpr (.reg .X2), .imm 7#64, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst := rfl

theorem parser_opt_c6_rfl :
    ⸨prog|
      movz x0, #42
      movn x0, #0x1234
      movz x0, #0x5678
      movk x0, #0x1234, lsl #32
      movn x0, #0x5678
      movk x0, #0xedc3, lsl #32
      adds x0, x1, #0x123, lsl #12
      subs w0, w1, #5, lsl #12
      ands w0, w1, #7
      ldr w0, [x1, x2, lsl #2]
      str x0, [x1, x2, lsl #3]
    ⸩ =
      armGpr.movi (.reg .X0) 42#64 ++
      armGpr.movi (.reg .X0) (~~~0x1234#64) ++
      armGpr.movi (.reg .X0) 0x1234_0000_5678#64 ++
      armGpr.movi (.reg .X0) (~~~0x123c_0000_5678#64) ++
      (armGpr.op (.add i64) (.gpr (.reg .X1), .imm 0x123000#64, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.sub i32) (.gpr (.reg .X1), .imm 0x5000#32, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.and i32) (.gpr (.reg .X1), .imm 7#32, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.load i32 (.reg .X0)
        (.baseIdxDisp (.reg .X1) (.reg .X2) .s4 0)).elim [] Prod.fst ++
      (armGpr.store i64 (.gpr (.reg .X0))
        (.baseIdxDisp (.reg .X1) (.reg .X2) .s8 0)).elim [] Prod.fst := rfl

theorem parser_opt_a2_a3_rfl :
    ⸨prog|
      ands xzr, x1, #0x80000000
      ands wzr, w1, w2
      ldr w0, [x1, x2, lsl #2]
    ⸩ =
      (armGpr.testOp 64 true (.gpr (.reg .X1)) (.imm 0x80000000#64) (.flag .ne)).elim [] Prod.fst ++
      (armGpr.testOp 32 false (.gpr (.reg .X1)) (.gpr (.reg .X2)) (.flag .eq)).elim [] Prod.fst ++
      (armGpr.load i32 (.reg .X0)
        (.baseIdxDisp (.reg .X1) (.reg .X2) .s4 0)).elim [] Prod.fst := rfl

theorem parser_opt_s2_rfl :
    ⸨prog|
      cbz w0, L_tgt
      cbnz x1, L_tgt
      ubfm w16, w2, #0, #7
      cbz w16, L_tgt
      tbz x2, #5, L_tgt
      tbnz w3, #31, L_tgt
    ⸩ =
      (armGpr.cmpZeroJcc .eq 32 (.reg .X0) "L_tgt").elim [] Prod.fst ++
      (armGpr.cmpZeroJcc .ne 64 (.reg .X1) "L_tgt").elim [] Prod.fst ++
      (armGpr.cmpZeroJcc .eq 8 (.reg .X2) "L_tgt").elim [] Prod.fst ++
      (armGpr.testJcc false 64 (.reg .X2) 32#64 "L_tgt").elim [] Prod.fst ++
      (armGpr.testJcc true 32 (.reg .X3) 0x80000000#32 "L_tgt").elim [] Prod.fst := rfl

theorem parser_opt_w3_rfl :
    ⸨prog|
      str wzr, [x0]
      strh wzr, [x1]
      strb wzr, [x2]
      str xzr, [x3]
      ldrsb x0, [x1]
      ldrsh x0, [x1]
      add x0, x1, x2, lsl #3
      add w0, w1, w2, lsl #2
      csel w0, w1, wzr, eq
      csinc w0, w1, wzr, ne
      csel x0, x1, xzr, eq
      csinc x0, x1, xzr, eq
      csinv x0, x1, xzr, eq
      ubfm w0, w1, #31, #31
      ands wzr, w1, #0xff
      orn w0, wzr, w1
    ⸩ =
      (armGpr.store i32 (.imm 0#32) (.baseDisp (.reg .X0) 0)).elim [] Prod.fst ++
      (armGpr.store i16 (.imm 0#16) (.baseDisp (.reg .X1) 0)).elim [] Prod.fst ++
      (armGpr.store .bool (.imm false) (.baseDisp (.reg .X2) 0)).elim [] Prod.fst ++
      (armGpr.store i64 (.imm 0#64) (.baseDisp (.reg .X3) 0)).elim [] Prod.fst ++
      (armGpr.loadSext 8 64 (.reg .X0) (.baseDisp (.reg .X1) 0)).elim [] Prod.fst ++
      (armGpr.loadSext 16 64 (.reg .X0) (.baseDisp (.reg .X1) 0)).elim [] Prod.fst ++
      (armGpr.leaArith 64 (some (.reg .X1)) (.reg .X2) .s8 0 (.reg .X0)).elim [] Prod.fst ++
      (armGpr.leaArith 32 (some (.reg .X1)) (.reg .X2) .s4 0 (.reg .X0)).elim [] Prod.fst ++
      (armGpr.op (.and .bool) (.gpr (.reg .X1), .flag .eq, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.or .bool) (.gpr (.reg .X1), .flag .eq, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.select i64) (.flag .eq, .gpr (.reg .X1), .imm 0#64, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.select i64) (.flag .eq, .gpr (.reg .X1), .imm 1#64, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.select i64) (.flag .eq, .gpr (.reg .X1), .imm (-1#64), ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.cmp .slt i32) (.gpr (.reg .X1), .imm 0#32, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.cmp .eq i8) (.gpr (.reg .X1), .imm 0#8, ())
        (.flag .eq, ()) .default).elim [] Prod.fst ++
      (armGpr.op (.sub i32) (.imm (-1#32), .gpr (.reg .X1), ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst := rfl

theorem parser_opt_uxtw_rfl :
    ⸨prog|
      ldr w0, [x1, w2, uxtw #2]
      ldr x0, [x1, w2, uxtw #3]
      ldrh w0, [x1, w2, uxtw #1]
      ldrb w0, [x1, w2, uxtw #0]
      ldrsb x0, [x1, w2, uxtw #0]
      ldrsh x0, [x1, w2, uxtw #1]
      str w0, [x1, w2, uxtw #2]
      str x0, [x1, w2, uxtw #3]
      add x0, x1, w2, uxtw #3
      add x0, x1, w2, uxtw #4
      add x0, x1, w2, uxtw #2
      add x0, x0, #8
      ubfiz x0, x1, #3, #32
    ⸩ =
      (armLoadZextIdx i32 (.reg .X0) (.reg .X1) (.reg .X2) .s4 0).elim [] Prod.fst ++
      (armLoadZextIdx i64 (.reg .X0) (.reg .X1) (.reg .X2) .s8 0).elim [] Prod.fst ++
      (armLoadZextIdx i16 (.reg .X0) (.reg .X1) (.reg .X2) .s2 0).elim [] Prod.fst ++
      (armLoadZextIdx i8 (.reg .X0) (.reg .X1) (.reg .X2) .s1 0).elim [] Prod.fst ++
      (armLoadSextZextIdx 8 64 (.reg .X0) (.reg .X1) (.reg .X2) .s1 0).elim [] Prod.fst ++
      (armLoadSextZextIdx 16 64 (.reg .X0) (.reg .X1) (.reg .X2) .s2 0).elim [] Prod.fst ++
      (armStoreZextIdx i32 (.gpr (.reg .X0)) (.reg .X1) (.reg .X2) .s4 0).elim [] Prod.fst ++
      (armStoreZextIdx i64 (.gpr (.reg .X0)) (.reg .X1) (.reg .X2) .s8 0).elim [] Prod.fst ++
      (armLeaArithZext (some (.reg .X1)) (.reg .X2) 3 0 (.reg .X0)).elim [] Prod.fst ++
      (armLeaArithZext (some (.reg .X1)) (.reg .X2) 4 0 (.reg .X0)).elim [] Prod.fst ++
      (armLeaArithZext (some (.reg .X1)) (.reg .X2) 2 8 (.reg .X0)).elim [] Prod.fst ++
      (armLeaArithZext none (.reg .X1) 3 0 (.reg .X0)).elim [] Prod.fst := rfl

theorem parser_w5_isel_rfl :
    ⸨prog|
      ldrsw x0, [x1]
      add x0, x1, x2, lsl #2
      add x0, x0, #8
      ubfm w0, w2, #30, #29
      add w0, w0, #4
      add w0, w1, #12
    ⸩ =
      (armGpr.loadSext 32 64 (.reg .X0) (.baseDisp (.reg .X1) 0)).elim [] Prod.fst ++
      (armGpr.leaArith 64 (some (.reg .X1)) (.reg .X2) .s4 8 (.reg .X0)).elim [] Prod.fst ++
      (armGpr.leaArith 32 none (.reg .X2) .s4 4 (.reg .X0)).elim [] Prod.fst ++
      (armGpr.leaArith 32 none (.reg .X1) .s1 12 (.reg .X0)).elim [] Prod.fst := rfl

theorem parser_w62_ccmp_csneg_rfl :
    ⸨prog|
      ccmp w0, w1, #4, ne
      ccmp x0, #5, #4, eq
      ccmn w0, #1, #1, ge
      csneg w0, w1, w1, ne
      csneg x0, x1, x1, eq
      ands wzr, w2, #1
      csneg w0, w1, w1, ne
    ⸩ =
      (armCcmp .eq true .eq 32 (.gpr (.reg .X0)) (.gpr (.reg .X1))).elim [] (·.2.1) ++
      (armCcmp .eq false .ne 64 (.gpr (.reg .X0)) (.imm 5#64)).elim [] (·.2.1) ++
      (armCcmp .lt true .sle 32 (.gpr (.reg .X0)) (.imm (-1#32))).elim [] (·.2.1) ++
      (armSelectNeg 32 (.flag .ne) (.reg .X1) false (.reg .X0)).elim [] Prod.fst ++
      (armSelectNeg 64 (.flag .ne) (.reg .X1) true (.reg .X0)).elim [] Prod.fst ++
      (armSelectNeg 32 (.gpr (.reg .X2)) (.reg .X1) false (.reg .X0)).elim [] Prod.fst := rfl

theorem parser_a2_core_rfl :
    ⸨prog|
      ldur x0, [x1, #-8]
      ldur w0, [x1, #-4]
      ldurb w0, [x1, #-1]
      ldurh w0, [x1, #-2]
      ldursb x0, [x1, #-3]
      ldursh x0, [x1, #-6]
      ldursw x0, [x1, #-12]
      stur x0, [x1, #-16]
      stur w0, [x1, #3]
      sturb w0, [x1, #-256]
      sturh w0, [x1, #255]
      add x0, x1, x1, lsl #1
      ubfm x0, x0, #63, #62
      add x0, x1, x1, lsl #2
      ubfm x0, x0, #63, #62
      add w0, w1, w1, lsl #1
      ubfm w0, w0, #30, #29
      movz x17, #100
      ccmp w0, w17, #4, eq
      movz x0, #0x9abc
      movk x0, #0x5678, lsl #16
      movk x0, #0x1234, lsl #32
    ⸩ =
      (armGpr.load i64 (.reg .X0) (.baseDisp (.reg .X1) (-8))).elim [] Prod.fst ++
      (armGpr.load i32 (.reg .X0) (.baseDisp (.reg .X1) (-4))).elim [] Prod.fst ++
      (armGpr.load i8 (.reg .X0) (.baseDisp (.reg .X1) (-1))).elim [] Prod.fst ++
      (armGpr.load i16 (.reg .X0) (.baseDisp (.reg .X1) (-2))).elim [] Prod.fst ++
      (armGpr.loadSext 8 64 (.reg .X0) (.baseDisp (.reg .X1) (-3))).elim [] Prod.fst ++
      (armGpr.loadSext 16 64 (.reg .X0) (.baseDisp (.reg .X1) (-6))).elim [] Prod.fst ++
      (armGpr.loadSext 32 64 (.reg .X0) (.baseDisp (.reg .X1) (-12))).elim [] Prod.fst ++
      (armGpr.store i64 (.gpr (.reg .X0)) (.baseDisp (.reg .X1) (-16))).elim [] Prod.fst ++
      (armGpr.store i32 (.gpr (.reg .X0)) (.baseDisp (.reg .X1) 3)).elim [] Prod.fst ++
      (armGpr.store i8 (.gpr (.reg .X0)) (.baseDisp (.reg .X1) (-256))).elim [] Prod.fst ++
      (armGpr.store i16 (.gpr (.reg .X0)) (.baseDisp (.reg .X1) 255)).elim [] Prod.fst ++
      (armGpr.op (.mul i64) (.gpr (.reg .X1), .imm 6#64, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.mul i64) (.gpr (.reg .X1), .imm 10#64, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armGpr.op (.mul i32) (.gpr (.reg .X1), .imm 12#32, ())
        (.gpr (.reg .X0), ()) .default).elim [] Prod.fst ++
      (armCcmp .eq false .ne 32 (.gpr (.reg .X0)) (.imm 100#32)).elim [] (·.2.1) ++
      emitClean (armMovImm3I .X0 0x0000_1234_5678_9abc#64) := rfl

end ParserChecks

/-! ## `PureB` Bounds for `armCcmp` & `armSelectNeg` -/

theorem armCcmp_pureB {prevCond isOr co n pa pb dstCond c cl}
    (h : armCcmp prevCond isOr co n pa pb = some (dstCond, c, cl)) : PureB c := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, ci, _⟩, h1, h2⟩
  cases h2; refine PureIns.emitClean (n := 5) ?_
  rcases armCcmpIns_eq_some h1 with ⟨_, _, hcases⟩
  rcases hcases with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, hi⟩ | ⟨_, _, _, _, _, hi⟩
  · exact (PureIns.single rfl).mono (by decide)
  · exact armCcmpImmIns?_isPure hi
  · exact armCcmpImmIns?_isPure hi

theorem armSelectNeg_pureB {n pc rx negFirst rd c cl}
    (h : armSelectNeg n pc rx negFirst rd = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (n := 2) fun _ _ h1 => by
    dsimp only [armSelectNegIns] at h1
    cases hwok : ([8, 16, 32, 64].contains n)
    · rw [hwok] at h1; cases h1
    · rw [hwok, if_not_true_eq] at h1
      cases rx with
      | SP => cases h1
      | reg x => cases rd with
        | SP => cases h1
        | reg d =>
          dsimp only [Bind.bind, Option.bind] at h1
          cases pc with
          | vec v => exact v.elim
          | imm b =>
            dsimp only at h1
            cases hneg : (if b then negFirst else !negFirst)
            · rw [hneg] at h1; cases Option.some.inj h1; exact (PureIns.single rfl).mono (by decide)
            · rw [hneg] at h1; cases Option.some.inj h1; exact (PureIns.single rfl).mono (by decide)
          | flag cond => cases h1; exact (PureIns.single rfl).mono (by decide)
          | gpr r => cases r with
            | SP => cases h1
            | reg rc => cases h1; exact PureIns.two rfl rfl

end LeanQbe.T.Arm64
