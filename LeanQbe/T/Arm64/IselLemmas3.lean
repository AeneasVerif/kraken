module

public import LeanQbe.T.Arm64.IselLemmas3a

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 3 (`armOpScr`, `armLeaArith*`, `PureB`)

Scratch-preserving fallback `armOpScr_keep_fallsTo`, scratch-aware ALU/compare/select specs,
`armLeaArith*` proofs, and `PureB` bounds, re-exporting `LeanQbe.T.Arm64.IselLemmas3a`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-! ## 3. Scratch-Preserving Fallback `armOpScr_keep_fallsTo` (`OPT-7b`) -/

private theorem armKeepFin1 {h : Host} {k : Nat} {t0 : Ty} {rs sig : List Ty} (hrs : rs = [t0])
    {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig} (d : XReg)
    (dsts : Tup (PDst Reg Empty ArmCond) rs)
    (hdsts : dsts = hrs ▸ ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [t0]))
    {scr : List (Reg × BitVec 64)} {ci : List Instr} {clob : FlagMask} {rv : Val t0}
    {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hwpP : @Program.wp h (emitClean ci) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) t0 rv ∧
      (armZeroExtOp code pas dsts = true → AbiGprHolds (armMach.getGpr s' (.reg d)) t0 rv) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s)
    (hP : P (hrs ▸ ((rv, ()) : Tup Val [t0])))
    (hdS : XRegOrSp.reg d ∉ armScratch := by assumption) :
    armMach.FallsTo armCondReads h k (emitClean ci)
      (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t'} {ht : rs = [t']} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armZeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t' (ht ▸ rvs).1)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scr s' ∧
        armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16)) post := by
  letI := h; subst hrs; subst hdsts
  refine armFallsTo_of_wp (armWp_mono hwpP fun s' ⟨hg, habi, hm, hfr, hsc⟩ => ?_)
  refine ⟨⟨⟨(rv, ()), hP, .cons hg .nil, ?_⟩, hm, hsc,
      hfr.1 (.reg .X16) fun hm => hdS ((List.mem_singleton.mp hm) ▸ x16_mem_scratch)⟩,
    ⟨fun r hr => hfr.1 r fun hm => hr (by rw [List.mem_singleton.mp hm]; simp [tupDstGprs]), hfr.2⟩⟩
  intro t' ht rd hrd hz
  have hteq : t0 = t' := List.cons.inj ht |>.1; subst hteq
  have hrd' : XRegOrSp.reg d = rd := by cases hrd; rfl
  subst hrd'; exact habi hz

private theorem armKeepFinBits {h : Host} {k n : Nat} {rs sig : List Ty} (hrs : rs = [.bits n])
    {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig} (d : XReg)
    (dsts : Tup (PDst Reg Empty ArmCond) rs)
    (hdsts : dsts = hrs ▸ ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]))
    {scr : List (Reg × BitVec 64)} {ci : List Instr} {clob : FlagMask} {rv : BitVec n}
    {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hwpB : @Program.wp h (emitClean ci) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) rv ∧
      (n = 32 → armMach.getGpr s' (.reg d) = rv.setWidth 64) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s)
    (h32 : armZeroExtOp code pas dsts = true → n = 32)
    (hP : P (hrs ▸ ((rv, ()) : Tup Val [.bits n])))
    (hdS : XRegOrSp.reg d ∉ armScratch := by assumption) :
    armMach.FallsTo armCondReads h k (emitClean ci)
      (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t'} {ht : rs = [t']} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armZeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t' (ht ▸ rvs).1)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scr s' ∧
        armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16)) post := by
  letI := h; subst hrs; subst hdsts
  exact armKeepFin1 rfl d _ rfl (armWp_mono hwpB fun s' ⟨hg, h32v, hm, hfr, hsc⟩ =>
    ⟨hg, (fun hz => by obtain rfl := h32 hz; exact ⟨by decide, h32v rfl⟩), hm, hfr, hsc⟩) hP hdS


private theorem armKeepShift816_shl_wp [Host] {n : Nat} (hn : n = 8 ∨ n = 16)
    (d ra : XReg) (cb va : BitVec n) {scr : List (Reg × BitVec 64)} {s : MachineData}
    (hdS : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hra32 : ((s.regs.getXReg ra).toBitVec.setWidth 32).setWidth n = va) :
    let dir := if cb.toNat % n == 0 then armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh ra))
      else armIselInsI (.UBFM (zr d .W32) (zr ra .W32) (32 - cb.toNat % n) (31 - cb.toNat % n))
    _root_.Program.wp (emitClean [dir]) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va <<< (cb.toNat % n)) ∧
      (n = 32 → armMach.getGpr s' (.reg d) = (va <<< (cb.toNat % n)).setWidth 64) ∧
      armMach.mem s' = armMach.mem s ∧ armMach.Frame armCondReads s s' [.reg d] [] maskNone ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  have ⟨hn64, hn32, hn0, hne32⟩ : n ≤ 64 ∧ n < 32 ∧ 0 < n ∧ n ≠ 32 := by
    rcases hn with rfl | rfl <;> decide
  by_cases hamt0 : (cb.toNat % n == 0) = true
  · simp only [hamt0, ↓reduceIte]
    exact armWrDst_scr_of_eq hn64 d hdS hscr
      (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp .W32 d ra s)
      (by simp only [RegWidth.bits, MemWidth.bits]
          rw [BitVec.setWidth_setWidth_of_le _ hn64, hra32, beq_iff_eq.mp hamt0,
            BitVec.shiftLeft_zero])
      (fun h => absurd h hne32)
  · simp only [hamt0, Bool.false_eq_true, ↓reduceIte]
    have hamt : cb.toNat % n < n := Nat.mod_lt _ hn0
    have hpos : 0 < cb.toNat % n := Nat.pos_of_ne_zero fun h => hamt0 (beq_iff_eq.mpr h)
    have hmod : (32 - cb.toNat % n) % 32 = 32 - cb.toNat % n := Nat.mod_eq_of_lt (by omega)
    exact armWrDst_scr_of_eq hn64 d hdS hscr
      (by rw [emitClean_cons, emitClean_nil]
          exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
            simp only [t_step_simp]
            have hubfm := evalUBFM_lsl (w := .W32)
              ((s.regs.getXReg ra).toBitVec.setWidth 32) (by omega : cb.toNat % n < 32)
            simp only [RegWidth.bits, MemWidth.bits, hmod] at hubfm
            rw [hubfm]; exact hk _ rfl)
      (by rw [BitVec.setWidth_setWidth_of_le _ hn64]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi,
            show i < 32 by omega, decide_true, Bool.true_and]
          by_cases hlt : i < cb.toNat % n
          · simp only [hlt, decide_true, Bool.not_true, Bool.false_and]
          · have hbi := congrArg (fun z => z.getLsbD (i - cb.toNat % n)) hra32
            simp only [BitVec.getLsbD_setWidth, show i - cb.toNat % n < n by omega,
              decide_true, Bool.true_and] at hbi
            simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hbi])
      (fun h => absurd h hne32)

private def armShiftNat (sk : ArmShiftK) {n : Nat} (va : BitVec n) (amt : Nat) : BitVec n :=
  match sk with | .shl => va <<< amt | .lshr => va >>> amt | .ashr => va.sshiftRight amt

private def armShiftImmDir3264 (sk : ArmShiftK) (w : RegWidth) (d ra : XReg) (amt : Nat) : Instr :=
  if amt == 0 then armIselInsI (.ORR_s (zr d w) (xzr w) (sh ra))
  else match sk with
    | .shl => armIselInsI (.UBFM (zr d w) (zr ra w) ((w.bits - amt) % w.bits) (w.bits - 1 - amt))
    | .lshr => armIselInsI (.UBFM (zr d w) (zr ra w) amt (w.bits - 1))
    | .ashr => armIselInsI (.SBFM (zr d w) (zr ra w) amt (w.bits - 1))

private theorem armKeepShift3264_wp [Host] (sk : ArmShiftK) {n : Nat} (hn : n = 32 ∨ n = 64)
    (d ra : XReg) (cb va : BitVec n) {scr : List (Reg × BitVec 64)} {s : MachineData}
    (hdS : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hra : (s.regs.getXReg ra).toBitVec.setWidth n = va) :
    let amt := cb.toNat % n
    _root_.Program.wp (emitClean [armShiftImmDir3264 sk (armWidthOf n) d ra amt]) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) (armShiftNat sk va amt) ∧
      (n = 32 → armMach.getGpr s' (.reg d) = (armShiftNat sk va amt).setWidth 64) ∧
      armMach.mem s' = armMach.mem s ∧ armMach.Frame armCondReads s s' [.reg d] [] maskNone ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  have ⟨hn64, hn0⟩ : n ≤ 64 ∧ 0 < n := by rcases hn with rfl | rfl <;> decide
  have hww : n = (armWidthOf n).bits := by rcases hn with rfl | rfl <;> rfl
  by_cases hamt0 : (cb.toNat % n == 0) = true
  · have hz : cb.toNat % n = 0 := beq_iff_eq.mp hamt0
    have hrv : armShiftNat sk va 0 = va := by
      cases sk <;> simp only [armShiftNat, BitVec.shiftLeft_zero, BitVec.ushiftRight_zero,
        BitVec.sshiftRight_zero]
    dsimp only [armShiftImmDir3264]; simp only [hz, hrv, beq_self_eq_true, ↓reduceIte]
    exact armWrDst_scr_of_eq hn64 d hdS hscr
      (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp (armWidthOf n) d ra s)
      (by rw [← hww, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, hra])
      (fun e => by subst e; rw [← hww, hra])
  · dsimp only [armShiftImmDir3264]; simp only [hamt0, Bool.false_eq_true, ↓reduceIte]
    have hwp : _root_.Program.wp (emitClean [match sk with
        | .shl => armIselInsI (.UBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (((armWidthOf n).bits - cb.toNat % n) % (armWidthOf n).bits)
            ((armWidthOf n).bits - 1 - cb.toNat % n))
        | .lshr => armIselInsI (.UBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (cb.toNat % n) ((armWidthOf n).bits - 1))
        | .ashr => armIselInsI (.SBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (cb.toNat % n) ((armWidthOf n).bits - 1))])
        (fun s' => s' = wr s d ((armShiftNat sk
          ((s.regs.getXReg ra).toBitVec.setWidth (armWidthOf n).bits)
          (cb.toNat % n)).setWidth 64)) (fun _ _ => False) s := by
      rw [emitClean_cons, emitClean_nil]
      have h0 := armShiftImmDir_wp sk (armWidthOf n) d ra (cb.toNat % n) (hww ▸ Nat.mod_lt _ hn0) s
      cases sk <;> exact h0
    exact armWrDst_scr_of_eq hn64 d hdS hscr hwp
      (by rw [← hww, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, hra])
      (fun e => by subst e; rw [← hww, hra])

private def armShiftOpCode (sk : ArmShiftK) (n : Nat) : OpCode [.bits n, .bits n] [.bits n] :=
  match sk with | .shl => .shl (.bits n) | .lshr => .lshr (.bits n) | .ashr => .ashr (.bits n)

private theorem armShiftOpCode_wp_res {sk : ArmShiftK} {n : Nat} {va vb : BitVec n}
    {P : Tup Val [.bits n] → Prop} (hwp : (armShiftOpCode sk n).wp (va, vb, ()) P) :
    P (armShiftNat sk va (vb.toNat % n), ()) := by cases sk <;> exact hwp

private theorem armKeepShift_wp [Host] {n : Nat} (sk : ArmShiftK) (ra : XReg) (cb : BitVec n)
    (d : XReg) {vh : VariantHint} {ci : List Instr} {clob : FlagMask} {va : BitVec n}
    {scr : List (Reg × BitVec 64)} {s : MachineData} (hn : n ∈ [8, 16, 32, 64])
    (hc : armOpIns (armShiftOpCode sk n) (.gpr (.reg ra), .imm cb, ()) (.gpr (.reg d), ()) vh =
      some (ci, clob))
    (hdS : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) (.gpr (.reg ra)) va) :
    let rv : BitVec n := armShiftNat sk va (cb.toNat % n)
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) rv ∧
      (armZeroExtOp (armShiftOpCode sk n) (.gpr (.reg ra), .imm cb, ()) (.gpr (.reg d), ()) =
          true → AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) rv) ∧
      armMach.mem s' = armMach.mem s ∧ armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := hpa.2
  have hc' : armShiftOpIns sk n (.gpr (.reg ra)) (.imm cb) d = some (ci, clob) := by
    cases sk <;> exact hc
  have hsplit : (n = 8 ∨ n = 16) ∨ (n = 32 ∨ n = 64) := by
    rcases mem_armWidths hn with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hsplit with hn816 | hn3264
  · have ⟨hn64, hn32, hn0, hne32⟩ : n ≤ 64 ∧ n ≤ 32 ∧ 0 < n ∧ n ≠ 32 := by
      rcases hn816 with rfl | rfl <;> decide
    have hra32 : ((s.regs.getXReg ra).toBitVec.setWidth 32).setWidth n = va := by
      rwa [BitVec.setWidth_setWidth_of_le _ hn32]
    cases sk with
    | shl =>
      have hci : ci = [if cb.toNat % n == 0 then armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh ra))
          else armIselInsI (.UBFM (zr d .W32) (zr ra .W32) (32 - cb.toNat % n) (31 - cb.toNat % n))]
          ∧ clob = maskNone := by
        rcases hn816 with rfl | rfl <;> exact Prod.mk.inj (Option.some.inj hc'.symm)
      rcases hci with ⟨rfl, rfl⟩
      exact armWp_mono (armKeepShift816_shl_wp hn816 d ra cb va hdS hscr hra32)
        fun _ ⟨hg, _, hm, hfr, hsc⟩ =>
          ⟨hg, (fun hz => by rcases hn816 with rfl | rfl <;> cases hz), hm, hfr, hsc⟩
    | lshr =>
      have hci : ci = [armIselInsI (.UBFM (zr d .W32) (zr ra .W32) (cb.toNat % n) (n - 1))] ∧
          clob = maskNone := by
        rcases hn816 with rfl | rfl <;> exact Prod.mk.inj (Option.some.inj hc'.symm)
      rcases hci with ⟨rfl, rfl⟩
      refine armWp_mono (by
        rw [emitClean_cons, emitClean_nil]
        exact armDirFallsTo_wp (Q := fun s' => s' = wr s d ((va >>> (cb.toNat % n)).setWidth 64))
          fun {_} _ _ _ _ hk => by
            simp only [t_step_simp]
            rw [ubfm_lshr_subword hn816 _ hra32 (Nat.mod_lt _ hn0), ← setWidth64_of_zext hn32]
            exact hk _ rfl) ?_
      rintro s' rfl
      exact ⟨⟨hn64, by dsimp only [armMach]; rw [get_wr_same,
          BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]; rfl⟩,
        fun _ => ⟨hn64, get_wr_same s d _⟩,
        rfl, frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
    | ashr =>
      have hci : ci = [armIselInsI (.SBFM (zr d .W32) (zr ra .W32) (cb.toNat % n) (n - 1))] ∧
          clob = maskNone := by
        rcases hn816 with rfl | rfl <;> exact Prod.mk.inj (Option.some.inj hc'.symm)
      rcases hci with ⟨rfl, rfl⟩
      refine armWp_mono (armWrDst_scr_of_eq hn64 d hdS hscr
        (by rw [emitClean_cons, emitClean_nil]
            exact armDirFallsTo_wp (Q := fun s' =>
              s' = wr s d ((evalSBFM (w := .W32) ((s.regs.getXReg ra).toBitVec.setWidth 32)
                (cb.toNat % n) (n - 1)).setWidth 64))
              fun {_} _ _ _ _ hk => by simp only [t_step_simp]; exact hk _ rfl)
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64,
              sbfm_ashr_subword hn816 _ hra32 (Nat.mod_lt _ hn0)]; rfl)
        (fun h => absurd h hne32))
        fun _ ⟨hg, _, hm, hfr, hsc⟩ =>
          ⟨hg, (fun hz => by rcases hn816 with rfl | rfl <;> cases hz), hm, hfr, hsc⟩
  · have hci : ci = [armShiftImmDir3264 sk (armWidthOf n) d ra (cb.toNat % n)] ∧
        clob = maskNone := by
      rcases hn3264 with rfl | rfl <;> cases sk <;> exact Prod.mk.inj (Option.some.inj hc'.symm)
    rcases hci with ⟨rfl, rfl⟩
    refine armWp_mono (armKeepShift3264_wp sk hn3264 d ra cb va hdS hscr hra)
      fun _ ⟨hg, h32v, hm, hfr, hsc⟩ => ⟨hg, fun hz => ?_, hm, hfr, hsc⟩
    rcases hn3264 with rfl | rfl
    · exact ⟨by decide, h32v rfl⟩
    · cases sk <;> cases hz

private theorem armWidthGuard_some {α : Type} {n : Nat} {x : Option α} {y : α}
    (h : (if [8, 16, 32, 64].contains n = true then x else none) = some y) :
    n ∈ [8, 16, 32, 64] ∧ x = some y := by
  cases hn : [8, 16, 32, 64].contains n
  · rw [hn] at h; cases h
  · rw [hn] at h; exact ⟨by simp only [List.contains_eq_mem, decide_eq_true_eq] at hn; exact hn, h⟩

private theorem armWidthNotGuard_some {α : Type} {n : Nat} {x : Option α} {y : α}
    (h : (if ![8, 16, 32, 64].contains n = true then none else x) = some y) :
    n ∈ [8, 16, 32, 64] ∧ x = some y := by
  cases hn : [8, 16, 32, 64].contains n
  · rw [hn] at h; cases h
  · rw [hn] at h; exact ⟨by simp only [List.contains_eq_mem, decide_eq_true_eq] at hn; exact hn, h⟩

private theorem armExtBounds_some {α : Type} {m n a b : Nat} {x : Option α} {y : α}
    (h : (if (!([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble a b)) = true
      then none else x) = some y) : n ∈ [8, 16, 32, 64] ∧ a ≤ b := by
  cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble a b)
  · rw [hok] at h; cases h
  · simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, Nat.le_of_ble_eq_true hok.2⟩

private theorem armZeroExtOp_and_width3 {n : Nat} {pa pb : PArg Reg Empty ArmCond (.bits n)}
    {d : XReg} (hz : armZeroExtOp (.and (.bits n)) (pa, pb, ()) (.gpr (.reg d), ()) = true)
    (h32 : n ≠ 32) : n = 8 ∨ n = 16 := by
  by_cases h8 : n = 8
  · exact Or.inl h8
  · by_cases h16 : n = 16
    · exact Or.inr h16
    · exfalso
      change (n == 32 || ((n == 8 || n == 16) && _)) = true at hz
      rw [beq_false_of_ne h32, beq_false_of_ne h8, beq_false_of_ne h16] at hz; cases hz

private theorem armKeepScr_cases {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg Empty ArmCond) sig} (hkeep : armKeepScr code pas = true)
    {Goal : {sig rs : List Ty} → (code : OpCode sig rs) → Tup (PArg Reg Empty ArmCond) sig → Prop}
    (hCopy : ∀ t pa, Goal (.copy t) (pa, ()))
    (hBitcast : ∀ t u htu pa, Goal (.bitcast t u htu) (pa, ()))
    (hZext : ∀ m n pa, Goal (.zext m n) (pa, ()))
    (hOfBool : ∀ n pa, Goal (.ofBool n) (pa, ()))
    (hSext : ∀ m n pa, Goal (.sext m n) (pa, ()))
    (hTrunc : ∀ m n pa, Goal (.trunc m n) (pa, ()))
    (hNeg : ∀ t pa, Goal (.neg t) (pa, ()))
    (hNot : ∀ t pa, Goal (.not t) (pa, ()))
    (hShift : ∀ (sk : ArmShiftK) n ra (cb : BitVec n), n ∈ [8, 16, 32, 64] →
      Goal (armShiftOpCode sk n) (.gpr (.reg ra), .imm cb, ())) :
    Goal code pas := by
  have doSh : ∀ (sk : ArmShiftK) (t : Ty) (pas : Tup (PArg Reg Empty ArmCond) [t, t]),
      armKeepScr (match sk with | .shl => .shl t | .lshr => .lshr t | .ashr => .ashr t) pas = true →
      Goal (match sk with | .shl => .shl t | .lshr => .lshr t | .ashr => .ashr t) pas := by
    intro sk t pas hk
    cases t with
    | bits n =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩
      cases pa with
      | vec vr => exact vr.elim | imm _ => cases sk <;> cases hk
      | gpr r => cases r with
        | SP => cases sk <;> cases hk
        | reg ra => cases pb with
          | vec vr => exact vr.elim | gpr _ => cases sk <;> cases hk
          | imm cb =>
            have hn : n ∈ [8, 16, 32, 64] := by
              have h' : [8, 16, 32, 64].contains n = true := by cases sk <;> exact hk
              simp only [List.contains_eq_mem, decide_eq_true_eq] at h'; exact h'
            cases sk with
            | shl => exact hShift .shl n ra cb hn
            | lshr => exact hShift .lshr n ra cb hn
            | ashr => exact hShift .ashr n ra cb hn
    | _ => cases sk <;> cases hk
  cases code with
  | copy t => rcases pas with ⟨pa, ⟨⟩⟩; exact hCopy t pa
  | bitcast t u htu => rcases pas with ⟨pa, ⟨⟩⟩; exact hBitcast t u htu pa
  | zext m n => rcases pas with ⟨pa, ⟨⟩⟩; exact hZext m n pa
  | ofBool n => rcases pas with ⟨pa, ⟨⟩⟩; exact hOfBool n pa
  | sext m n => rcases pas with ⟨pa, ⟨⟩⟩; exact hSext m n pa
  | trunc m n => rcases pas with ⟨pa, ⟨⟩⟩; exact hTrunc m n pa
  | neg t => rcases pas with ⟨pa, ⟨⟩⟩; exact hNeg t pa
  | «not» t => rcases pas with ⟨pa, ⟨⟩⟩; exact hNot t pa
  | shl t => exact doSh .shl t pas hkeep
  | lshr t => exact doSh .lshr t pas hkeep
  | ashr t => exact doSh .ashr t pas hkeep
  | _ => cases hkeep

private theorem armKeepScr_opIns_cases {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {dsts : Tup (PDst Reg Empty ArmCond) rs}
    {vh : VariantHint} {ci : List Instr} {clob : FlagMask}
    (hkeep : armKeepScr code pas = true) (hc : armOpIns code pas dsts vh = some (ci, clob))
    {Goal : {sig rs : List Ty} → (code : OpCode sig rs) →
      Tup (PArg Reg Empty ArmCond) sig → Tup (PDst Reg Empty ArmCond) rs → Prop}
    (hCopyBool : ∀ pa d, armOpIns (.copy .bool) (pa, ()) (.gpr (.reg d), ()) vh = some (ci, clob) →
      Goal (.copy .bool) (pa, ()) (.gpr (.reg d), ()))
    (hCopyBits : ∀ n pa d, n ∈ [8, 16, 32, 64] → armCopyBitsIns n pa d = some (ci, clob) →
      Goal (.copy (.bits n)) (pa, ()) (.gpr (.reg d), ()))
    (hBitcast : ∀ m (hsz : (Ty.bits m).size = (Ty.bits m).size) pa d,
      m ∈ [8, 16, 32, 64] → armCopyBitsIns m pa d = some (ci, clob) →
      Goal (.bitcast (.bits m) (.bits m) hsz) (pa, ()) (.gpr (.reg d), ()))
    (hZext : ∀ m n pa d, armZextOpIns m n pa d = some (ci, clob) →
      Goal (.zext m n) (pa, ()) (.gpr (.reg d), ()))
    (hOfBool : ∀ n pa d, armOfBoolOpIns n pa d = some (ci, clob) →
      Goal (.ofBool n) (pa, ()) (.gpr (.reg d), ()))
    (hSext : ∀ m n pa d, armSextOpIns m n pa d = some (ci, clob) →
      Goal (.sext m n) (pa, ()) (.gpr (.reg d), ()))
    (hTrunc : ∀ m n pa d, armTruncOpIns m n pa d = some (ci, clob) →
      Goal (.trunc m n) (pa, ()) (.gpr (.reg d), ()))
    (hNeg : ∀ n pa d, armOpIns (.neg (.bits n)) (pa, ()) (.gpr (.reg d), ()) vh = some (ci, clob) →
      Goal (.neg (.bits n)) (pa, ()) (.gpr (.reg d), ()))
    (hNotBool : ∀ pa d, armOpIns (.not .bool) (pa, ()) (.gpr (.reg d), ()) vh = some (ci, clob) →
      Goal (.not .bool) (pa, ()) (.gpr (.reg d), ()))
    (hNotBits : ∀ n pa d,
      armOpIns (.not (.bits n)) (pa, ()) (.gpr (.reg d), ()) vh = some (ci, clob) →
      Goal (.not (.bits n)) (pa, ()) (.gpr (.reg d), ()))
    (hShift : ∀ (sk : ArmShiftK) n ra (cb : BitVec n) d, n ∈ [8, 16, 32, 64] →
      armOpIns (armShiftOpCode sk n) (.gpr (.reg ra), .imm cb, ()) (.gpr (.reg d), ()) vh =
        some (ci, clob) →
      Goal (armShiftOpCode sk n) (.gpr (.reg ra), .imm cb, ()) (.gpr (.reg d), ())) :
    Goal code pas dsts := by
  revert hc
  refine armKeepScr_cases hkeep (Goal := fun {sig rs} code pas =>
      ∀ (dsts : Tup (PDst Reg Empty ArmCond) rs),
        armOpIns code pas dsts vh = some (ci, clob) → Goal code pas dsts)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ dsts
  · intro t pa dsts hc
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · cases t with
      | bool => exact hCopyBool pa d hc
      | bits n =>
        obtain ⟨hn, hcb⟩ := armWidthGuard_some hc
        exact hCopyBits n pa d hn hcb
      | float _ | pair _ _ => cases hc
    · cases t <;> cases hc
    · cases hc
  · intro t u htu pa dsts hc
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · cases t <;> cases u <;> try cases hc
      rename_i m n; have hmn : m = n := htu; subst hmn
      change (if ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains m) = true
        then armCopyBitsIns m pa d else none) = _ at hc
      rw [Bool.and_self] at hc
      obtain ⟨hm, hcb⟩ := armWidthGuard_some hc
      exact hBitcast m htu pa d hm hcb
    · cases t <;> cases u <;> cases hc
    · cases t <;> cases hc
  · intro m n pa dsts hc
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · exact hZext m n pa d hc
    · cases hc
  · intro n pa dsts hc
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · exact hOfBool n pa d hc
    · cases hc
  · intro m n pa dsts hc
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · exact hSext m n pa d hc
    · cases hc
  · intro m n pa dsts hc
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · exact hTrunc m n pa d hc
    · cases hc
  · intro t pa dsts hc
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · cases t with | bits n => exact hNeg n pa d hc | _ => cases hc
    · cases t <;> cases hc
    · cases hc
  · intro t pa dsts hc
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · cases t with
      | bool => exact hNotBool pa d hc | bits n => exact hNotBits n pa d hc | _ => cases hc
    · cases t <;> cases hc
    · cases hc
  · intro sk n ra cb hn dsts hc
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · exact hShift sk n ra cb d hn hc
    · cases sk <;> cases hc

private theorem armKeep_bool01_wp [Host] {ci : List Instr} {d : XReg} {b : Bool}
    {scr : List (Reg × BitVec 64)} {s : MachineData}
    {P : Prop} (hdS : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hwp : _root_.Program.wp (emitClean ci)
      (fun s' => s' = wr s d (BitVec.ofNat 64 b.toNat)) (fun _ _ => False) s) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) .bool b ∧
      (P → AbiGprHolds (armMach.getGpr s' (.reg d)) .bool b) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] maskNone ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  refine armWp_mono hwp ?_
  rintro s' rfl
  exact ⟨by simp only [GprHolds, get_wr_same]; cases b <;> rfl,
    fun _ => abiGprHolds_bool_01' (get_wr_same s d _),
    rfl, frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩

private theorem armKeep_copyBits_wp [Host] {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)}
    {d : XReg} {ci : List Instr} {clob : FlagMask} {va : BitVec n}
    {scr : List (Reg × BitVec 64)} {s : MachineData}
    (hn : n ∈ [8, 16, 32, 64]) (hcb : armCopyBitsIns n pa d = some (ci, clob))
    (hdS : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) va ∧
      ((n = 32 ∨ pa = .imm va) → AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) va) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn; have hnw := mem_armWidths_le_armWidth hn
  cases pa with
  | vec vr => exact vr.elim
  | imm cv =>
    rcases Option.some.inj hcb with ⟨rfl, rfl⟩
    have hcv : cv = va := hpa; subst hcv
    refine armWp_mono (armMovImm_wp d (cv.setWidth 64) s) ?_
    rintro s' rfl
    exact ⟨⟨hn64, by
        dsimp only [armMach]
        rw [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]⟩,
      fun _ => ⟨hn64, get_wr_same s d _⟩, rfl, frame_wr d _ List.mem_cons_self maskNone,
      scrOk_wr_nonScr hscr hdS⟩
  | gpr r => cases r with | SP => cases hcb | reg rx =>
    rcases Option.some.inj hcb with ⟨rfl, rfl⟩
    have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
      simpa only [Machine.PArgHolds, GprHolds, armMach, get_reg] using hpa.2
    refine armWp_mono (armWrDst_scr_of_eq hn64 d hdS hscr
      (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp (armWidthOf n) d rx s)
      (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw, hrx])
      (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx]))
      fun _ ⟨hg, h32, hm, hfr, hsc⟩ =>
        ⟨hg, fun hor => hor.elim (fun e => by subst e; exact ⟨by decide, h32 rfl⟩)
          (fun h => by cases h), hm, hfr, hsc⟩

private theorem armKeep_negBits_wp [Host] {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)}
    {d : XReg} {vh : VariantHint} {ci : List Instr} {clob : FlagMask} {va : BitVec n}
    {scr : List (Reg × BitVec 64)} {s : MachineData}
    (hc : armOpIns (.neg (.bits n)) (pa, ()) (.gpr (.reg d), ()) vh = some (ci, clob))
    (hdS : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) (-va) ∧
      (n = 32 → armMach.getGpr s' (.reg d) = (-va).setWidth 64) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  obtain ⟨hn, hc'⟩ := armWidthNotGuard_some hc
  have hn64 := mem_armWidths_le_64 hn; have hnw := mem_armWidths_le_armWidth hn
  cases pa with
  | vec vr => exact vr.elim
  | imm cv =>
    rcases Option.some.inj hc' with ⟨rfl, rfl⟩
    have hcv : cv = va := hpa; subst hcv
    exact armWrDst_scr_of_eq hn64 d hdS hscr (armMovImm_wp d ((-cv).setWidth 64) s)
      (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
      (fun hn32 => by subst hn32; rfl)
  | gpr r => cases r with | SP => cases hc' | reg rx =>
    rcases Option.some.inj hc' with ⟨rfl, rfl⟩
    have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := hpa.2
    exact armWrDst_scr_of_eq hn64 d hdS hscr
      (by rw [emitClean_cons, emitClean_nil]; exact armSubNegDir_wp (armWidthOf n) d rx s)
      (by rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
        BitVec.setWidth_setWidth_of_le _ hnw, hrx])
      (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])

private theorem armKeep_notBits_wp [Host] {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)}
    {d : XReg} {vh : VariantHint} {ci : List Instr} {clob : FlagMask} {va : BitVec n}
    {scr : List (Reg × BitVec 64)} {s : MachineData}
    (hc : armOpIns (.not (.bits n)) (pa, ()) (.gpr (.reg d), ()) vh = some (ci, clob))
    (hdS : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) (~~~va) ∧
      (n = 32 → armMach.getGpr s' (.reg d) = (~~~va).setWidth 64) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  obtain ⟨hn, hc'⟩ := armWidthNotGuard_some hc
  have hn64 := mem_armWidths_le_64 hn
  cases pa with
  | vec vr => exact vr.elim
  | imm cv =>
    rcases Option.some.inj hc' with ⟨rfl, rfl⟩
    have hcv : cv = va := hpa; subst hcv
    exact armWrDst_scr_of_eq hn64 d hdS hscr (armMovImm_wp d ((~~~cv).setWidth 64) s)
      (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
      (fun hn32 => by subst hn32; rfl)
  | gpr r => cases r with | SP => cases hc' | reg rx =>
    rcases Option.some.inj hc' with ⟨rfl, rfl⟩
    have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := hpa.2
    exact armWrDst_scr_of_eq hn64 d hdS hscr
      (by rw [emitClean_cons, emitClean_nil]; exact armOrnNotDir_wp (armWidthOf n) d rx s)
      (by apply BitVec.eq_of_getLsbD_eq; intro i hi
          rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp [hi, armWidthOf, ← hrx])
      (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])

private theorem armKeep_copyBool_wp [Host] {pa : PArg Reg Empty ArmCond .bool} {d : XReg}
    {vh : VariantHint} {ci : List Instr} {clob : FlagMask} {b : Bool}
    {scr : List (Reg × BitVec 64)} {s : MachineData}
    (hc : armOpIns (.copy .bool) (pa, ()) (.gpr (.reg d), ()) vh = some (ci, clob))
    (hdS : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s .bool pa b) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) .bool b ∧
      (armZeroExtOp (.copy .bool) (pa, ()) (.gpr (.reg d), ()) = true →
        AbiGprHolds (armMach.getGpr s' (.reg d)) .bool b) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  cases pa with
  | vec vr => exact vr.elim
  | gpr r => cases r with | SP => cases hc | reg rx =>
    rcases Option.some.inj hc with ⟨rfl, rfl⟩
    refine armWp_mono (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp .W32 d rx s) ?_
    rintro s' rfl
    refine ⟨?_, (fun hz => by cases hz), rfl,
      frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
    have hrx : (s.regs.getXReg rx).toBitVec.setWidth 8 = BitVec.ofNat 8 b.toNat := by
      simpa only [Machine.PArgHolds, GprHolds, get_reg] using hpa
    simp only [GprHolds, get_wr_same, RegWidth.bits, MemWidth.bits,
      BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
      BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hrx]
  | imm cb =>
    rcases Option.some.inj hc with ⟨rfl, rfl⟩
    have hcb : cb = b := hpa; subst hcb
    exact armKeep_bool01_wp hdS hscr (armMovImm_wp d (BitVec.ofNat 64 cb.toNat) s)
  | flag cond =>
    rcases Option.some.inj hc with ⟨rfl, rfl⟩
    have hpc : cond.interp s.status = b := hpa
    exact armKeep_bool01_wp hdS hscr (by
      rw [emitClean_cons, emitClean_nil]
      simpa only [hpc] using armCset64_wp d cond s)

private theorem armKeep_notBool_wp [Host] {pa : PArg Reg Empty ArmCond .bool} {d : XReg}
    {vh : VariantHint} {ci : List Instr} {clob : FlagMask} {a : Bool}
    {scr : List (Reg × BitVec 64)} {s : MachineData}
    (hc : armOpIns (.not .bool) (pa, ()) (.gpr (.reg d), ()) vh = some (ci, clob))
    (hdS : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s .bool pa a) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) .bool (!a) ∧
      (armZeroExtOp (.not .bool) (pa, ()) (.gpr (.reg d), ()) = true →
        AbiGprHolds (armMach.getGpr s' (.reg d)) .bool (!a)) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  cases pa with
  | vec vr => exact vr.elim
  | imm cb =>
    rcases Option.some.inj hc with ⟨rfl, rfl⟩
    have hcb : cb = a := hpa; subst hcb
    exact armKeep_bool01_wp hdS hscr (armMovImm_wp d (BitVec.ofNat 64 (!cb).toNat) s)
  | flag cond =>
    rcases Option.some.inj hc with ⟨rfl, rfl⟩
    have hpc : cond.interp s.status = a := hpa
    exact armKeep_bool01_wp hdS hscr (by
      rw [emitClean_cons, emitClean_nil]
      simpa only [armNegCond_interp, hpc] using armCset64_wp d (armNegCond cond) s)
  | gpr r => cases r with | SP => cases hc | reg rx =>
    rcases Option.some.inj hc with ⟨rfl, rfl⟩
    have hrx : (s.regs.getXReg rx).toBitVec.setWidth 8 = BitVec.ofNat 8 a.toNat := by
      simpa only [Machine.PArgHolds, GprHolds, armMach, get_reg] using hpa
    refine armWp_mono (by
      rw [emitClean_cons, emitClean_nil]
      exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
        simp only [t_step_simp, ConstExpr.interp!, Reg64s.setRegOrSp, Reg64s.setRegOrSp64,
          RegWidth.bits]
        exact hk _ rfl) ?_
    rintro s' rfl
    refine ⟨?_, (fun hz => by cases hz), rfl,
      frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
    simp only [GprHolds, get_reg, Reg64s.getXReg_setXReg_same]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), setWidth8_xor,
      BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hrx]
    cases a <;> decide

private theorem dstGpr_not_scratch {t : Ty} {d : XReg}
    (hdsts : ∀ r ∈ @tupDstGprs Reg Empty ArmCond [t] (.gpr (.reg d), ()), r ∉ armScratch) :
    XRegOrSp.reg d ∉ armScratch :=
  hdsts (.reg d) (List.mem_append_left _ List.mem_cons_self)

public theorem armOpScr_keep_fallsTo {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hkeep : armKeepScr code pas = true)
    (hc_in : armOp code pas dsts vh = some (c, clob))
    (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armZeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scr s' ∧
        armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16)) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  revert hdsts hrel hwp
  refine armKeepScr_opIns_cases hkeep hc
    (Goal := fun {sig rs} code pas dsts =>
      ∀ (vs : Tup Val sig) (P : Tup Val rs → Prop),
      (∀ r ∈ tupDstGprs dsts, r ∉ armScratch) →
      TRel (armMach.PArgHolds s) pas vs → code.wp vs P →
      armMach.FallsTo armCondReads h k (emitClean ci) (tupDstGprs dsts ++ armScratch) [] clob s
        (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
            (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
              armZeroExtOp code pas dsts = true →
              AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1)) ∧
          armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scr s' ∧
          armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16)) post)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ vs P
  · intro pa d hci vs P hdsts hrel hwp; rcases vs with ⟨va, ⟨⟩⟩
    exact armKeepFin1 rfl d _ rfl (armKeep_copyBool_wp hci (dstGpr_not_scratch hdsts) hscr
      (trel1_inv hrel)) hwp (dstGpr_not_scratch hdsts)
  · intro n pa d hn hcb vs P hdsts hrel hwp; rcases vs with ⟨va, ⟨⟩⟩
    have hdS := dstGpr_not_scratch hdsts
    refine armKeepFin1 rfl d _ rfl (armWp_mono (armKeep_copyBits_wp hn hcb hdS hscr
      (trel1_inv hrel)) fun _ ⟨hg, habi, hm, hfr, hsc⟩ => ⟨hg, fun hz => habi ?_, hm, hfr, hsc⟩)
      hwp hdS
    cases pa with
    | vec vr => exact vr.elim
    | imm cv => exact Or.inr (congrArg PArg.imm (trel1_inv hrel))
    | gpr r => cases r with | SP => cases hcb | reg rx =>
      left; rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> first | rfl | cases hz
  · intro m hsz pa d hm hcb vs P hdsts hrel hwp; rcases vs with ⟨va, ⟨⟩⟩
    have hdS := dstGpr_not_scratch hdsts
    have hwp' : P (va, ()) := by dsimp only [OpCode.wp, toBits, ofBits] at hwp; simpa using hwp
    exact armKeepFin1 rfl d _ rfl (armWp_mono (armKeep_copyBits_wp hm hcb hdS hscr (trel1_inv hrel))
      fun _ ⟨hg, habi, hm, hfr, hsc⟩ => ⟨hg, fun hz => habi (Or.inl (beq_iff_eq.mp hz)),
        hm, hfr, hsc⟩) hwp' hdS
  · intro m n pa d hci vs P hdsts hrel hwp; rcases vs with ⟨va, ⟨⟩⟩
    have hdS := dstGpr_not_scratch hdsts
    exact armKeepFin1 rfl d _ rfl (armWp_mono (armZextOp_scr_wp pa d hdS hci (trel1_inv hrel)
      (armExtBounds_some (by dsimp only [armZextOpIns] at hci; exact hci)).2 hscr)
      fun _ ⟨hg, habi, hm, hfr, hsc⟩ => ⟨hg, fun _ => habi, hm, hfr, hsc⟩) hwp hdS
  · intro n pa d hci vs P hdsts hrel hwp; rcases vs with ⟨b, ⟨⟩⟩
    have hdS := dstGpr_not_scratch hdsts
    exact armKeepFin1 rfl d _ rfl (armWp_mono (armOfBoolOp_scr_wp pa d hdS hci (trel1_inv hrel)
      hscr) fun _ ⟨hg, habi, hm, hfr, hsc⟩ => ⟨hg, fun _ => habi, hm, hfr, hsc⟩) hwp hdS
  · intro m n pa d hci vs P hdsts hrel hwp; rcases vs with ⟨va, ⟨⟩⟩
    have hdS := dstGpr_not_scratch hdsts
    exact armKeepFinBits rfl d _ rfl (armSextOp_scr_wp pa d hdS hci (trel1_inv hrel)
      (armExtBounds_some (by dsimp only [armSextOpIns] at hci; exact hci)).2 hscr)
      (fun hz => beq_iff_eq.mp hz) hwp hdS
  · intro m n pa d hci vs P hdsts hrel hwp; rcases vs with ⟨va, ⟨⟩⟩
    have hdS := dstGpr_not_scratch hdsts
    obtain ⟨hn, hnm⟩ := armExtBounds_some (by dsimp only [armTruncOpIns] at hci; exact hci)
    exact armKeepFin1 rfl d _ rfl (armWp_mono (armTruncOp_scr_wp pa d hdS hci (trel1_inv hrel) hnm
      hscr) fun _ ⟨hg, habi, hm, hfr, hsc⟩ => ⟨hg, fun hz => ⟨mem_armWidths_le_64 hn, habi (by
        change (n == 32 || ((n == 8 || n == 16) &&
          armHasNoGprArg (sig := [.bits m]) (pa, ()))) = true at hz
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
        exact hz.elim Or.inl fun ⟨_, hnog⟩ => Or.inr hnog)⟩, hm, hfr, hsc⟩) hwp hdS
  · intro n pa d hci vs P hdsts hrel hwp; rcases vs with ⟨va, ⟨⟩⟩
    have hdS := dstGpr_not_scratch hdsts
    exact armKeepFinBits rfl d _ rfl (armKeep_negBits_wp hci hdS hscr (trel1_inv hrel))
      (fun hz => beq_iff_eq.mp hz)
      (by dsimp only [OpCode.wp, lift1, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
          exact hwp) hdS
  · intro pa d hci vs P hdsts hrel hwp; rcases vs with ⟨va, ⟨⟩⟩
    have hdS := dstGpr_not_scratch hdsts
    exact armKeepFin1 rfl d _ rfl (armKeep_notBool_wp hci hdS hscr (trel1_inv hrel))
      (by dsimp only [OpCode.wp, lift1] at hwp; exact hwp) hdS
  · intro n pa d hci vs P hdsts hrel hwp; rcases vs with ⟨va, ⟨⟩⟩
    have hdS := dstGpr_not_scratch hdsts
    exact armKeepFinBits rfl d _ rfl (armKeep_notBits_wp hci hdS hscr (trel1_inv hrel))
      (fun hz => beq_iff_eq.mp hz)
      (by dsimp only [OpCode.wp, lift1, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
          exact hwp) hdS
  · intro sk n ra cb d hn hci vs P hdsts hrel hwp
    have hdS := dstGpr_not_scratch hdsts
    rcases vs with ⟨va, vb, ⟨⟩⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel
    have hcb : cb = vb := hpb; subst hcb
    exact armKeepFin1 rfl d _ rfl (armKeepShift_wp sk ra cb d hn hci hdS hscr hpa)
      (armShiftOpCode_wp_res hwp) hdS

/-! ## 4. Scratch-Aware ALU / Compare / Select Helper `armOpScr_alu_spec` (`OPT-7b`) -/

private theorem armZeroExtOp_bin_eq32 {n : Nat} {code : OpCode [.bits n, .bits n] [.bits n]}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    (hz : armZeroExtOp code (pa, pb, ()) (.gpr (.reg d), ()) = true)
    (hnotAnd : code ≠ .and (.bits n)) (hnotLshr : code ≠ .lshr (.bits n)) : n = 32 := by
  cases code with
  | «and» _ => exact absurd rfl hnotAnd
  | lshr _ => exact absurd rfl hnotLshr
  | _ => exact beq_iff_eq.mp hz

public theorem armOpScr_bin_spec {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
    (bk : ArmBinK) {code : OpCode [.bits n, .bits n] [.bits n]}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} (d : XReg)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {va vb : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : (armBinOpScrIns scr bk n pa pb d).map (fun (c, cl, s') => (emitClean c, cl, s')) =
      some (c, clob, scrOut))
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
          armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16))) post := by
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
    refine armFallsTo_of_wp (armWp_mono
      (armBinOpScr_and816_abi_wp hn816 pa pb d hz hci hd hscr hpa hpb)
      fun s' ⟨habi, hm, hfr, hs, hx16, _⟩ =>
        ⟨⟨⟨(va &&& vb, ()), hres, .cons habi.toGprHolds .nil, fun _ => habi⟩, hm, hs,
          fun hr => congrArg UInt64.toBitVec (hx16 (hr.elim id fun ⟨h, _⟩ => by cases h))⟩, hfr⟩)
  · refine armFallsTo_of_wp
      (armWp_mono (armBinOpScr_wp bk pa pb d hci hd hga hgb hscr hpa hpb)
        fun s' ⟨hg, hm, hfr, hs, hx16⟩ =>
          ⟨⟨⟨(armBinEval bk va vb, ()), hres, .cons hg.1 .nil, ?_⟩, hm, hs,
            fun hr => congrArg UInt64.toBitVec (hx16 hr)⟩, hfr⟩)
    intro hz
    have hn32 : n = 32 := by
      by_cases hAnd : code = .and (.bits n)
      · subst hAnd
        by_cases h32 : n = 32
        · exact h32
        · exact False.elim (hzAnd ⟨rfl, armZeroExtOp_and_width3 hz h32, hz⟩)
      · exact armZeroExtOp_bin_eq32 hz hAnd hbk.2
    subst hn32
    exact ⟨by decide, hg.2 rfl⟩


public theorem armOpScr_cmp_spec {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
    (o : CmpOp) {pa pb : PArg Reg Empty ArmCond (.bits n)} (dst : PDst Reg Empty ArmCond .bool)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {va vb : BitVec n} {P : Tup Val [.bool] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc : (armCmpOpScrIns scr o n pa pb dst).map (fun (c, cl, s') => (emitClean c, cl, s')) =
      some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ armScratch)
    (hdsts : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hres : P (o.evalBits va vb, ())) :
    armMach.FallsTo armCondReads h k c (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch) []
        clob s
      (fun s' => P (o.evalBits va vb, ()) ∧
          TRel (as := [.bool]) (armMach.PDstHolds s') (dst, ()) (o.evalBits va vb, ()) ∧
          (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits va vb)) ∧
          (∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf →
            FlagCmpOk armMach armGpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        (armCmpKeepSa o n pa pb dst = true →
          armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16))) post := by
  letI := h
  obtain ⟨⟨ci, cl', scr'⟩, hci, hceq⟩ := Option.map_eq_some_iff.mp hc
  rcases hceq with ⟨rfl, rfl, rfl⟩
  have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
    hargs r (by rw [tupArgGprs_cons, List.mem_append]; exact Or.inl hr)
  have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
    hargs r (by
      rw [tupArgGprs_cons, List.mem_append, tupArgGprs_cons, List.mem_append]
      exact Or.inr (Or.inl hr))
  refine armFallsTo_of_wp
    (armWp_mono (armCmpOpScr_wp o pa pb dst hci hga hgb hdsts hscr hpa hpb)
      fun s' ⟨hpd, habi, hfc, hm, hfr, hs, hx16⟩ =>
        ⟨⟨hres, .cons hpd .nil, habi, hfc, hm, hs,
          fun hr => congrArg UInt64.toBitVec (hx16 hr)⟩, hfr⟩)

public theorem armOpScr_sel_spec {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
    {pc : PArg Reg Empty ArmCond .bool} {pa pb : PArg Reg Empty ArmCond (.bits n)} (d : XReg)
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {vc : Bool} {va vb : BitVec n} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : (armSelectOpScrIns scr n pc pa pb d).map (fun (c, cl, s') => (emitClean c, cl, s')) =
      some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bool, .bits n, .bits n]) (pc, pa, pb, ()), r ∉ armScratch)
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hpa : armMach.PArgHolds s (.bits n) pa va)
    (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hres : P (if vc then va else vb, ())) :
    armMach.FallsTo armCondReads h k c
        (@tupDstGprs Reg Empty ArmCond [.bits n] (.gpr (.reg d), ()) ++ armScratch) [] clob s
      (fun s' => P (if vc then va else vb, ()) ∧
          TRel (as := [.bits n]) (armMach.PDstHolds s') (.gpr (.reg d), ())
            (if vc then va else vb, ()) ∧
          (armZeroExtOp (.select (.bits n)) (pc, pa, pb, ()) (.gpr (.reg d), ()) = true →
            AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (if vc then va else vb)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ((∃ rx, pa = .gpr (.reg rx)) →
          armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16))) post := by
  letI := h
  obtain ⟨⟨ci, cl', scr'⟩, hci, hceq⟩ := Option.map_eq_some_iff.mp hc
  rcases hceq with ⟨rfl, rfl, rfl⟩
  have hgc : ∀ r ∈ pc.gprs, r ∉ armScratch := fun r hr =>
    hargs r (by rw [tupArgGprs_cons, List.mem_append]; exact Or.inl hr)
  have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
    hargs r (by
      rw [tupArgGprs_cons, List.mem_append, tupArgGprs_cons, List.mem_append]
      exact Or.inr (Or.inl hr))
  have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
    hargs r (by
      rw [tupArgGprs_cons, List.mem_append, tupArgGprs_cons, List.mem_append,
        tupArgGprs_cons, List.mem_append]
      exact Or.inr (Or.inr (Or.inl hr)))
  refine armFallsTo_of_wp
    (armWp_mono (armSelectOpScr_wp pc pa pb d hci hd hga hgb hgc hscr hpc hpa hpb)
      fun s' ⟨hg, hm, hfr, hs, hx16⟩ =>
        ⟨⟨hres, .cons hg.1 .nil, ?_, hm, hs,
          fun hr => congrArg UInt64.toBitVec (hx16 hr)⟩, ?_⟩)
  · intro hz
    have hn32 : n = 32 := beq_iff_eq.mp hz
    subst hn32
    exact ⟨by decide, hg.2 rfl⟩
  · simpa [tupDstGprs] using hfr


private theorem getGpr_wr_ne (s : MachineData) (d : XReg) (v : BitVec 64) {r : Reg}
    (h : r ≠ .reg d) : armMach.getGpr (wr s d v) r = armMach.getGpr s r :=
  get_wr_of_ne s d v r h

private theorem armLeaArithScr_disp_core [Host] {w : Nat} (hw : w = 32 ∨ w = 64)
    (d src : XReg) (dw : BitVec w) {addDisp : Instr}
    (hadd : armAddSubImmI? false (armWidthOf w) d src dw = some addDisp)
    {s₀ s₁ : MachineData} {baseVal : BitVec w}
    (hs1 : (s₁.regs.getXReg src).toBitVec.setWidth w = baseVal) (hdmem1 : s₁.dmem = s₀.dmem)
    {saOut : Option (ScrAddr Reg)}
    (hPost : ∀ val64,
      armMach.Frame armCondReads s₀ (wr s₁ d val64) (.reg d :: armScratch) [] maskNone ∧
      ScrAddrOk armMach armScratch (some (.reg .X16))
        (killScrAddr [.reg d] saOut) (wr s₁ d val64)) :
    _root_.Program.wp (emitClean [addDisp]) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) w (baseVal + dw) ∧
      armMach.mem s' = armMach.mem s₀ ∧
      armMach.Frame armCondReads s₀ s' (.reg d :: armScratch) [] maskNone ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [.reg d] saOut) s')
      (fun _ _ => False) s₁ := by
  have ⟨hw64, hwle⟩ : w ≤ 64 ∧ w ≤ (armWidthOf w).bits := by rcases hw with rfl | rfl <;> decide
  have hw32 : w = 32 → armWidthOf w = .W32 := fun e => by subst e; rfl
  rw [emitClean_cons, emitClean_nil]
  refine armWp_mono (armAddSubImmI_wp hw64 hwle hw32 false d src dw hadd s₁) ?_
  rintro s' ⟨val64, rfl, hval, hvalZ⟩
  simp only [Bool.false_eq_true, ↓reduceIte, hs1] at hval
  obtain ⟨hfr, hsa'⟩ := hPost val64
  refine ⟨⟨⟨hw64, by simpa only [GprHolds, armMach, get_wr_same] using hval⟩, fun e => ?_⟩,
    hdmem1, hfr, hsa'⟩
  subst e; have hz := hvalZ rfl
  simp only [Bool.false_eq_true, ↓reduceIte, hs1, BitVec.setWidth_eq] at hz
  simpa only [armMach, get_wr_same] using hz

private theorem armLeaArithScr_disp_wp [Host] {w : Nat} (hw : w = 32 ∨ w = 64)
    (d src : XReg) (dw : BitVec w) {addDisp : Instr}
    (hadd : armAddSubImmI? false (armWidthOf w) d src dw = some addDisp)
    {s₀ s₁ : MachineData} {baseVal : BitVec w} (hd : XRegOrSp.reg d ∉ armScratch)
    (hfr1 : armMach.Frame armCondReads s₀ s₁ armScratch [] maskNone)
    (hs1 : (s₁.regs.getXReg src).toBitVec.setWidth w = baseVal) (hdmem1 : s₁.dmem = s₀.dmem)
    {saOut : Option (ScrAddr Reg)}
    (hsa1 : ScrAddrOk armMach armScratch (some (.reg .X16)) saOut s₁) :
    _root_.Program.wp (emitClean [addDisp]) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) w (baseVal + dw) ∧
      armMach.mem s' = armMach.mem s₀ ∧
      armMach.Frame armCondReads s₀ s' (.reg d :: armScratch) [] maskNone ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [.reg d] saOut) s')
      (fun _ _ => False) s₁ :=
  armLeaArithScr_disp_core hw d src dw hadd hs1 hdmem1 fun val64 =>
    ⟨armFrame_scratch_wr hfr1 (frame_wr d _ List.mem_cons_self maskNone),
      scrAddrOk_kill_reg hd hsa1
        (getGpr_wr_ne s₁ d val64 fun e => by cases e; exact (xreg_ne_scratch_of_not_mem hd).1 rfl)
        fun r _ hnr => getGpr_wr_ne s₁ d val64 hnr⟩

private theorem armLeaArithScr_disp2_wp [Host] {w : Nat} (hw : w = 32 ∨ w = 64)
    (d : XReg) (v₁ : BitVec 64) (dw : BitVec w) {addDisp : Instr}
    (hadd : armAddSubImmI? false (armWidthOf w) d d dw = some addDisp)
    {s₀ : MachineData} {baseVal : BitVec w} (hd : XRegOrSp.reg d ∉ armScratch)
    (hv1 : v₁.setWidth w = baseVal) {sa : Option (ScrAddr Reg)}
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s₀) :
    _root_.Program.wp (emitClean [addDisp]) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) w (baseVal + dw) ∧
      armMach.mem s' = armMach.mem s₀ ∧
      armMach.Frame armCondReads s₀ s' (.reg d :: armScratch) [] maskNone ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [.reg d] sa) s')
      (fun _ _ => False) (wr s₀ d v₁) :=
  armLeaArithScr_disp_core (s₀ := s₀) (s₁ := wr s₀ d v₁) hw d d dw hadd
    (by rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, hv1]) rfl fun val64 =>
    have hne : ∀ r, r ≠ .reg d → armMach.getGpr (wr (wr s₀ d v₁) d val64) r = armMach.getGpr s₀ r :=
      fun r hnr => by rw [getGpr_wr_ne _ d val64 hnr, getGpr_wr_ne _ d v₁ hnr]
    ⟨⟨fun r hr => hne r fun e => hr (e ▸ List.mem_cons_self), fun v _ => v.elim, fun _ _ => rfl⟩,
      scrAddrOk_kill_reg hd hsa
        (hne _ fun e => by cases e; exact (xreg_ne_scratch_of_not_mem hd).1 rfl)
        fun r _ hnr => hne r hnr⟩

private theorem armLeaWr_post {w : Nat} (hw64 : w ≤ 64) {d : XReg} {s : MachineData}
    {res : BitVec w} {sa : Option (ScrAddr Reg)}
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s) :
    let v : BitVec 64 := res.setWidth 64
    GprHoldsZ (armMach.getGpr (wr s d v) (.reg d)) w res ∧
    armMach.mem (wr s d v) = armMach.mem s ∧
    armMach.Frame armCondReads s (wr s d v) (.reg d :: armScratch) [] maskNone ∧
    ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [.reg d] sa) (wr s d v) := by
  have hd16 : XRegOrSp.reg .X16 ≠ XRegOrSp.reg d := fun e => by
    cases e; exact (xreg_ne_scratch_of_not_mem hd).1 rfl
  have hk16 := getGpr_wr_ne s d (res.setWidth 64) hd16
  have hsa' := scrAddrOk_kill_reg hd hsa hk16 fun r _ hnr => getGpr_wr_ne s d _ hnr
  refine ⟨⟨⟨hw64, by dsimp only [armMach]; rw [get_wr_same,
      BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq]⟩,
    fun hw32 => by subst hw32; exact get_wr_same s d _⟩,
    rfl, frame_wr d _ List.mem_cons_self maskNone, hsa'⟩

private theorem of_not_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> first | rfl | cases h

private theorem ite_some_cases {α : Type} {b : Bool} {t e : Option α} {x : α}
    (h : (if b = true then t else e) = some x) :
    (b = true ∧ t = some x) ∨ (b = false ∧ e = some x) := by
  cases b with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => exact Or.inr ⟨rfl, h⟩

private theorem armW3264_props {w : Nat} (hw : w = 32 ∨ w = 64) (sc : AddrScale) :
    w ≤ 64 ∧ w = (armWidthOf w).bits ∧ sc.shift < (armWidthOf w).bits := by
  refine ⟨by rcases hw with rfl | rfl <;> decide, by rcases hw with rfl | rfl <;> rfl, ?_⟩
  have h1 : sc.shift ≤ 3 := by cases sc <;> decide
  have h2 : 3 < (armWidthOf w).bits := by rcases hw with rfl | rfl <;> decide
  omega

private theorem armLeaArithScrIns_cases {sa : Option (ScrAddr Reg)} {w : Nat}
    {base? : Option Reg} {idx : Reg} {sc : AddrScale} {disp : Int64} {rd : Reg}
    {ci : List Instr} {clob : FlagMask} {saOut : Option (ScrAddr Reg)}
    (hc : armLeaArithScrIns sa w base? idx sc disp rd = some (ci, clob, saOut))
    {Goal : Option Reg → Reg → Reg → List Instr → FlagMask → Option (ScrAddr Reg) → Prop}
    (hBase0 : ∀ d ri rb, w = 32 ∨ w = 64 → disp.toBitVec.setWidth w = 0#w →
      Goal (some (.reg rb)) (.reg ri) (.reg d)
        [armIselInsI (.ADD_s (zr d (armWidthOf w)) (zr rb (armWidthOf w))
          { reg := zr ri (armWidthOf w), amount := Int64.ofNat sc.shift, shift := .LSL })]
        maskNone sa)
    (hBaseHit : ∀ d ri rb addDisp, w = 64 →
      sa = some (.idxShift false (.reg rb) (.reg ri) sc) →
      armAddSubImmI? false (armWidthOf w) d .X16 (disp.toBitVec.setWidth w) = some addDisp →
      Goal (some (.reg rb)) (.reg ri) (.reg d) [addDisp] maskNone sa)
    (hBaseDisp : ∀ d ri rb addDisp, w = 32 ∨ w = 64 →
      armAddSubImmI? false (armWidthOf w) d d (disp.toBitVec.setWidth w) = some addDisp →
      Goal (some (.reg rb)) (.reg ri) (.reg d)
        [armIselInsI (.ADD_s (zr d (armWidthOf w)) (zr rb (armWidthOf w))
          { reg := zr ri (armWidthOf w), amount := Int64.ofNat sc.shift, shift := .LSL }),
          addDisp] maskNone sa)
    (hNoBase00 : ∀ d ri, w = 32 ∨ w = 64 → sc.shift = 0 → disp.toBitVec.setWidth w = 0#w →
      Goal none (.reg ri) (.reg d)
        [armIselInsI (.ORR_s (zr d (armWidthOf w)) (xzr (armWidthOf w)) (sh ri))] maskNone sa)
    (hNoBase0D : ∀ d ri addDisp, w = 32 ∨ w = 64 → sc.shift = 0 →
      armAddSubImmI? false (armWidthOf w) d ri (disp.toBitVec.setWidth w) = some addDisp →
      Goal none (.reg ri) (.reg d) [addDisp] maskNone sa)
    (hNoBaseS0 : ∀ d ri, w = 32 ∨ w = 64 → disp.toBitVec.setWidth w = 0#w →
      Goal none (.reg ri) (.reg d)
        [armIselInsI (.UBFM (zr d (armWidthOf w)) (zr ri (armWidthOf w))
          (((armWidthOf w).bits - sc.shift) % (armWidthOf w).bits)
          ((armWidthOf w).bits - 1 - sc.shift))] maskNone sa)
    (hNoBaseSD : ∀ d ri addDisp, w = 32 ∨ w = 64 →
      armAddSubImmI? false (armWidthOf w) d d (disp.toBitVec.setWidth w) = some addDisp →
      Goal none (.reg ri) (.reg d)
        [armIselInsI (.UBFM (zr d (armWidthOf w)) (zr ri (armWidthOf w))
          (((armWidthOf w).bits - sc.shift) % (armWidthOf w).bits)
          ((armWidthOf w).bits - 1 - sc.shift)), addDisp] maskNone sa) :
    Goal base? idx rd ci clob saOut := by
  dsimp only [armLeaArithScrIns] at hc
  rcases ite_some_cases hc with ⟨_, hc⟩ | ⟨hok, hc⟩
  · cases hc
  · have hw : w = 32 ∨ w = 64 := by
      rcases Bool.or_eq_true _ _ |>.mp (of_not_false hok) with h32 | h64
      · exact Or.inl (beq_iff_eq.mp h32)
      · exact Or.inr (beq_iff_eq.mp h64)
    cases rd with | SP => cases hc | reg d =>
    cases idx with | SP => cases hc | reg ri =>
    cases base? with
    | some rbase =>
      clear hNoBase00 hNoBase0D hNoBaseS0 hNoBaseSD
      cases rbase with | SP => cases hc | reg rb =>
      rcases ite_some_cases hc with ⟨hdisp, hc⟩ | ⟨_, hc⟩
      · rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
        exact hBase0 d ri rb hw (beq_iff_eq.mp hdisp)
      · rcases ite_some_cases hc with ⟨hhit, hc⟩ | ⟨_, hc⟩
        · obtain ⟨h64, hsa⟩ := Bool.and_eq_true _ _ |>.mp hhit
          obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
          rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
          exact hBaseHit d ri rb addDisp (beq_iff_eq.mp h64) (beq_iff_eq.mp hsa) hadd
        · obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
          rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
          exact hBaseDisp d ri rb addDisp hw hadd
    | none =>
      clear hBase0 hBaseHit hBaseDisp
      rcases ite_some_cases hc with ⟨hsh, hc⟩ | ⟨_, hc⟩
      · rcases ite_some_cases hc with ⟨hdisp, hc⟩ | ⟨_, hc⟩
        · rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
          exact hNoBase00 d ri hw (beq_iff_eq.mp hsh) (beq_iff_eq.mp hdisp)
        · obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
          rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
          exact hNoBase0D d ri addDisp hw (beq_iff_eq.mp hsh) hadd
      · rcases ite_some_cases hc with ⟨hdisp, hc⟩ | ⟨_, hc⟩
        · rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
          exact hNoBaseS0 d ri hw (beq_iff_eq.mp hdisp)
        · obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
          rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
          exact hNoBaseSD d ri addDisp hw hadd

private theorem armLeaArithScr_wp [Host] {sa : Option (ScrAddr Reg)} {w : Nat}
    {base? : Option Reg} {idx : Reg} {sc : AddrScale} {disp : Int64} {rd : Reg}
    {vb vi : BitVec w} {c : List Directive} {clob : FlagMask} {saOut : Option (ScrAddr Reg)}
    {s : MachineData}
    (hc : armLeaArithScr sa w base? idx sc disp rd = some (c, clob, saOut))
    (hbase : ∀ r, base? = some r → r ∉ armScratch) (hidx : idx ∉ armScratch) (hrd : rd ∉ armScratch)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hvb : ∀ r, base? = some r → GprHolds (armMach.getGpr s r) (.bits w) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits w) vi) :
    let res : BitVec w :=
      (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) + disp.toBitVec.setWidth w
    _root_.Program.wp c (fun s' =>
      GprHoldsZ (armMach.getGpr s' rd) w res ∧ armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (rd :: armScratch) [] clob ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [rd] saOut) s')
      (fun _ _ => False) s := by
  dsimp only [armLeaArithScr] at hc
  obtain ⟨⟨ci, cl', sa'⟩, hc', hEq⟩ := Option.map_eq_some_iff.mp hc
  rcases Prod.mk.inj hEq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
  revert hbase hidx hrd hvb hvi
  refine armLeaArithScrIns_cases hc'
    (Goal := fun base? idx rd ci clob saOut =>
      (∀ r, base? = some r → r ∉ armScratch) → idx ∉ armScratch → rd ∉ armScratch →
      (∀ r, base? = some r → GprHolds (armMach.getGpr s r) (.bits w) vb) →
      GprHolds (armMach.getGpr s idx) (.bits w) vi →
      let res : BitVec w :=
        (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) + disp.toBitVec.setWidth w
      _root_.Program.wp (emitClean ci) (fun s' =>
        GprHoldsZ (armMach.getGpr s' rd) w res ∧ armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob ∧
        ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [rd] saOut) s')
        (fun _ _ => False) s)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro d ri rb hw hd0 _ _ hrd hvb hvi
    obtain ⟨hw64, hww, hlt⟩ := armW3264_props hw sc
    rw [emitClean_cons, emitClean_nil]
    refine armWp_mono (armAddShiftLslDir_wp (armWidthOf w) d rb ri sc.shift hlt s) fun _ hs' => ?_
    have hrb : (s.regs.getXReg rb).toBitVec.setWidth w = vb := (hvb (.reg rb) rfl).2
    have hri : (s.regs.getXReg ri).toBitVec.setWidth w = vi := hvi.2
    subst hs'; rw [← hww, hrb, hri]
    simpa only [Option.isSome_some, ↓reduceIte, hd0, BitVec.add_zero] using
      armLeaWr_post hw64 (res := vb + (vi <<< sc.shift)) hrd hsa
  · intro d ri rb addDisp hw64 hsaEq hadd _ _ hrd hvb hvi
    subst hw64; subst hsaEq
    have hrb : (s.regs.getXReg rb).toBitVec = vb := by
      simpa only [GprHolds, armMach, get_reg, BitVec.setWidth_eq] using (hvb (.reg rb) rfl).2
    have hri : (s.regs.getXReg ri).toBitVec = vi := by
      simpa only [GprHolds, armMach, get_reg, BitVec.setWidth_eq] using hvi.2
    rcases hsa with ⟨sr, hsr, hmem, hregs, heval⟩; cases hsr
    have h16 : (s.regs.getXReg .X16).toBitVec.setWidth 64 = vb + (vi <<< sc.shift) := by
      change get s (.reg .X16) =
        ScrAddr.eval (get s) (.idxShift false (.reg rb) (.reg ri) sc) at heval
      simpa only [ScrAddr.eval, hrb, hri, get_reg, BitVec.setWidth_eq, Bool.false_eq_true,
        ↓reduceIte] using heval
    simpa only [Option.isSome_some, ↓reduceIte] using
      armLeaArithScr_disp_wp (.inr rfl) d .X16 (disp.toBitVec.setWidth 64) hadd hrd
        (Machine.Frame.refl armCondReads s armScratch [] maskNone) h16 rfl
        (saOut := some (.idxShift false (.reg rb) (.reg ri) sc))
        ⟨.reg .X16, rfl, hmem, hregs, heval⟩
  · intro d ri rb addDisp hw hadd _ _ hrd hvb hvi
    obtain ⟨hw64, hww, hlt⟩ := armW3264_props hw sc
    have hrb : (s.regs.getXReg rb).toBitVec.setWidth w = vb := (hvb (.reg rb) rfl).2
    have hri : (s.regs.getXReg ri).toBitVec.setWidth w = vi := hvi.2
    rw [emitClean_cons, emitClean_cons, emitClean_nil]
    refine armWp_cons (armAddShiftLslDir_wp (armWidthOf w) d rb ri sc.shift hlt s) ?_
    rintro s₁ rfl; rw [← hww, hrb, hri]
    simpa only [emitClean_cons, emitClean_nil, Option.isSome_some, ↓reduceIte] using
      armLeaArithScr_disp2_wp hw d ((vb + (vi <<< sc.shift)).setWidth 64)
        (disp.toBitVec.setWidth w) hadd hrd
        (by rw [BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq]) hsa
  · intro d ri hw hsh0 hd0 _ _ hrd _ hvi
    obtain ⟨hw64, hww, _⟩ := armW3264_props hw sc
    have hri : (s.regs.getXReg ri).toBitVec.setWidth w = vi := hvi.2
    rw [emitClean_cons, emitClean_nil]
    refine armWp_mono (armMovRegDir_wp (armWidthOf w) d ri s) fun _ hs' => ?_
    subst hs'; rw [← hww, hri]
    simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hsh0, BitVec.shiftLeft_zero,
      BitVec.zero_add, hd0, BitVec.add_zero] using armLeaWr_post hw64 (res := vi) hrd hsa
  · intro d ri addDisp hw hsh0 hadd _ _ hrd _ hvi
    have hri : (s.regs.getXReg ri).toBitVec.setWidth w = vi := hvi.2
    simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hsh0, BitVec.shiftLeft_zero,
      BitVec.zero_add] using armLeaArithScr_disp_wp hw d ri (disp.toBitVec.setWidth w) hadd hrd
        (Machine.Frame.refl armCondReads s armScratch [] maskNone) hri rfl hsa
  · intro d ri hw hd0 _ _ hrd _ hvi
    obtain ⟨hw64, hww, hlt⟩ := armW3264_props hw sc
    have hri : (s.regs.getXReg ri).toBitVec.setWidth w = vi := hvi.2
    rw [emitClean_cons, emitClean_nil]
    refine armWp_mono (armShiftImmDir_wp .shl (armWidthOf w) d ri sc.shift hlt s) fun _ hs' => ?_
    subst hs'; rw [← hww, hri]
    simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add, hd0,
      BitVec.add_zero] using armLeaWr_post hw64 (res := vi <<< sc.shift) hrd hsa
  · intro d ri addDisp hw hadd _ _ hrd _ hvi
    obtain ⟨hw64, hww, hlt⟩ := armW3264_props hw sc
    have hri : (s.regs.getXReg ri).toBitVec.setWidth w = vi := hvi.2
    rw [emitClean_cons, emitClean_cons, emitClean_nil]
    refine armWp_cons (armShiftImmDir_wp .shl (armWidthOf w) d ri sc.shift hlt s) ?_
    rintro s₁ rfl; rw [← hww, hri]
    simpa only [emitClean_cons, emitClean_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      BitVec.zero_add] using armLeaArithScr_disp2_wp hw d ((vi <<< sc.shift).setWidth 64)
        (disp.toBitVec.setWidth w) hadd hrd
        (by rw [BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq]) hsa

public theorem armLeaArithScr_spec {fn h k sa w base? idx sc disp rd c clob saOut vb vi s post}
    (hf : armGpr.leaArithScr? = some fn)
    (hc : fn sa w base? idx sc disp rd = some (c, clob, saOut))
    (hbase : ∀ r, base? = some r → r ∉ armScratch) (hidx : idx ∉ armScratch) (hrd : rd ∉ armScratch)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hvb : ∀ r, base? = some r → GprHolds (armMach.getGpr s r) (.bits w) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits w) vi) :
    let res : BitVec w :=
      (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) + disp.toBitVec.setWidth w
    armMach.FallsTo armGpr.condReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        (w = 32 → armGpr.zeroUpper32LeaArith = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h; cases hf
  exact armFallsTo_of_wp
    (armWp_mono (armLeaArithScr_wp hc hbase hidx hrd hsa hvb hvi)
      fun _ ⟨hg, hm, hfr, hsa'⟩ =>
        ⟨⟨hg.holds, fun hw _ => by subst hw; exact hg.zero32, hm, hsa'⟩, hfr⟩)

public theorem armLeaArithScr_noLab {sa w base? idx sc disp rd c clob saOut}
    (hc : armLeaArithScr sa w base? idx sc disp rd = some (c, clob, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  dsimp only [armLeaArithScr] at hc
  obtain ⟨⟨ci, cl', sa'⟩, _, h⟩ := Option.map_eq_some_iff.mp hc
  have h1 := (Prod.mk.inj h).1
  dsimp only at h1; rw [← h1]
  exact emitClean_noLab ci l

private theorem armExtendAmount?_some' {sh : Nat} {amt : ExtendAmount}
    (h : armExtendAmount? sh = some amt) : armExtendAmountToNat amt = sh := by
  rcases sh with _ | _ | _ | _ | _ | _ <;> cases h <;> rfl

private theorem evalUBFM_ubfiz32' (x : BitVec 64) {sh : Nat} (h1 : 1 ≤ sh) (h32 : sh ≤ 32) :
    evalUBFM (w := .W64) x (64 - sh) 31 = (x.setWidth 32).setWidth 64 <<< sh := by
  simp only [evalUBFM, RegWidth.bits, MemWidth.bits, BitVec.take, BitVec.zeroExtend]
  rw [Nat.mod_eq_of_lt (by omega : 64 - sh < 64), Nat.mod_eq_of_lt (by decide : 31 < 64)]
  simp only [show ¬(64 - sh ≤ 31) by omega, ↓reduceIte, show 64 - (64 - sh) = sh by omega]
  congr 1

private theorem armUbfmZextShiftDir_wp' [Host] (d ri : XReg) (shift : Nat) (h32 : shift ≤ 32)
    (s : MachineData) :
    _root_.Program.wp
      [Kraken.Directive.instr
        (if shift == 0 then armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh ri))
         else armIselInsI (.UBFM (zr d .W64) (zr ri .W64) (64 - shift) 31))]
      (fun s' => s' = wr s d (((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<< shift))
      (fun _ _ => False) s := by
  by_cases h0 : shift = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, BitVec.shiftLeft_zero]
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
        BitVec.zero_or, RegWidth.bits, MemWidth.bits]
      exact hk _ rfl
  · have hne : (shift == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp]; rw [evalUBFM_ubfiz32' _ (Nat.pos_of_ne_zero h0) h32]; exact hk _ rfl

private theorem armLeaZext_uxtw_disp_wp [Host] {sa : Option (ScrAddr Reg)}
    (d rb ri : XReg) (amt : ExtendAmount) (disp : Int64) {shift : Nat} {addDisp : Instr}
    {vb : BitVec 64} {vi : BitVec 32} {s : MachineData}
    (hadd : armAddSubImmI? false .W64 d d disp.toBitVec = some addDisp)
    (hrd : XRegOrSp.reg d ∉ armScratch)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hrb : (s.regs.getXReg rb).toBitVec = vb)
    (hri : (s.regs.getXReg ri).toBitVec.setWidth 32 = vi)
    (hamtNat : armExtendAmountToNat amt = shift) :
    _root_.Program.wp (emitClean [armAddUxtwI (.reg d) (.reg rb) ri amt, addDisp]) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits 64)
        (vb + (vi.setWidth 64 <<< shift) + disp.toBitVec) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [.reg d] sa) s')
      (fun _ _ => False) s := by
  rw [emitClean_cons, emitClean_cons, emitClean_nil]
  refine armWp_cons (armAddUxtwDir_wp d rb ri amt s) ?_
  rintro s₁ rfl
  have hwp := armLeaArithScr_disp2_wp (.inr rfl) d
    ((s.regs.getXReg rb).toBitVec +
      ((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<< armExtendAmountToNat amt)
    (disp.toBitVec.setWidth 64) hadd (baseVal := vb + (vi.setWidth 64 <<< shift)) hrd
    (by rw [BitVec.setWidth_eq, hrb, hri, hamtNat]) hsa
  refine armWp_mono hwp fun s' ⟨hg, hm, hfr, hsa'⟩ => ?_
  simpa only [BitVec.setWidth_eq] using ⟨hg.holds, hm, hfr, hsa'⟩

private theorem armLeaArithZextScrIns_cases {sa : Option (ScrAddr Reg)}
    {base? : Option Reg} {idx : Reg} {shift : Nat} {disp : Int64} {rd : Reg}
    {ci : List Instr} {clob : FlagMask} {saOut : Option (ScrAddr Reg)}
    (hc : armLeaArithZextScrIns sa base? idx shift disp rd = some (ci, clob, saOut))
    {Goal : Option Reg → Reg → Reg → List Instr → FlagMask → Option (ScrAddr Reg) → Prop}
    (hNone0 : ∀ d ri, shift ≤ 32 → disp.toBitVec = 0#64 →
      Goal none (.reg ri) (.reg d)
        [if shift == 0 then armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh ri))
         else armIselInsI (.UBFM (zr d .W64) (zr ri .W64) (64 - shift) 31)] maskNone sa)
    (hNoneD : ∀ d ri addDisp, shift ≤ 32 →
      armAddSubImmI? false .W64 d d disp.toBitVec = some addDisp →
      Goal none (.reg ri) (.reg d)
        [if shift == 0 then armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh ri))
         else armIselInsI (.UBFM (zr d .W64) (zr ri .W64) (64 - shift) 31), addDisp] maskNone sa)
    (hBase0 : ∀ d ri rb amt, armExtendAmountToNat amt = shift → disp.toBitVec = 0#64 →
      Goal (some (.reg rb)) (.reg ri) (.reg d)
        [armAddUxtwI (.reg d) (.reg rb) ri amt] maskNone sa)
    (hBaseHit : ∀ d ri rb sc addDisp, sc.shift = shift →
      sa = some (.idxShift true (.reg rb) (.reg ri) sc) →
      armAddSubImmI? false .W64 d .X16 disp.toBitVec = some addDisp →
      Goal (some (.reg rb)) (.reg ri) (.reg d) [addDisp] maskNone sa)
    (hBaseD : ∀ d ri rb amt addDisp, armExtendAmountToNat amt = shift →
      armAddSubImmI? false .W64 d d disp.toBitVec = some addDisp →
      Goal (some (.reg rb)) (.reg ri) (.reg d)
        [armAddUxtwI (.reg d) (.reg rb) ri amt, addDisp] maskNone sa) :
    Goal base? idx rd ci clob saOut := by
  dsimp only [armLeaArithZextScrIns] at hc
  cases rd with | SP => cases hc | reg d =>
  cases idx with | SP => cases hc | reg ri =>
  simp only [bind, Option.bind_some] at hc
  cases base? with
  | none =>
    clear hBase0 hBaseHit hBaseD
    rcases ite_some_cases hc with ⟨_, hc⟩ | ⟨hle, hc⟩
    · cases hc
    · have h32 : shift ≤ 32 := Nat.le_of_ble_eq_true (of_not_false hle)
      rcases ite_some_cases hc with ⟨hdisp, hc⟩ | ⟨_, hc⟩
      · rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
        exact hNone0 d ri h32 (by have := beq_iff_eq.mp hdisp; subst this; rfl)
      · obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
        rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
        exact hNoneD d ri addDisp h32 hadd
  | some rbase =>
    clear hNone0 hNoneD
    cases rbase with | SP => cases hc | reg rb =>
    obtain ⟨amt, hamt, hc⟩ := Option.bind_eq_some_iff.mp hc
    have hamtNat := armExtendAmount?_some' hamt
    rcases ite_some_cases hc with ⟨hdisp, hc⟩ | ⟨_, hc⟩
    · rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
      exact hBase0 d ri rb amt hamtNat (by have := beq_iff_eq.mp hdisp; subst this; rfl)
    · cases hsc : AddrScale.ofShift? shift with
      | none =>
        rw [hsc] at hc
        obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
        rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
        exact hBaseD d ri rb amt addDisp hamtNat hadd
      | some sc =>
        rw [hsc] at hc
        have hscShift : sc.shift = shift := by
          rcases shift with _ | _ | _ | _ | _ <;> cases hsc <;> rfl
        rcases ite_some_cases hc with ⟨hsaEq, hc⟩ | ⟨_, hc⟩
        · obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
          rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
          exact hBaseHit d ri rb sc addDisp hscShift (beq_iff_eq.mp hsaEq) hadd
        · obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
          rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
          exact hBaseD d ri rb amt addDisp hamtNat hadd

private theorem armLeaArithZextScr_wp [Host] {sa : Option (ScrAddr Reg)}
    {base? : Option Reg} {idx : Reg} {shift : Nat} {disp : Int64} {rd : Reg}
    {vb : BitVec 64} {vi : BitVec 32} {c : List Directive} {clob : FlagMask}
    {saOut : Option (ScrAddr Reg)} {s : MachineData}
    (hc : armLeaArithZextScr sa base? idx shift disp rd = some (c, clob, saOut))
    (hbase : ∀ r, base? = some r → r ∉ armScratch) (hidx : idx ∉ armScratch) (hrd : rd ∉ armScratch)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hvb : ∀ r, base? = some r → GprHolds (armMach.getGpr s r) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi) :
    let res : BitVec 64 :=
      (if base?.isSome then vb else 0#64) + (vi.setWidth 64 <<< shift) + disp.toBitVec
    _root_.Program.wp c (fun s' =>
      GprHolds (armMach.getGpr s' rd) (.bits 64) res ∧ armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (rd :: armScratch) [] clob ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [rd] saOut) s')
      (fun _ _ => False) s := by
  dsimp only [armLeaArithZextScr] at hc
  obtain ⟨⟨ci, cl', sa'⟩, hc', hEq⟩ := Option.map_eq_some_iff.mp hc
  rcases Prod.mk.inj hEq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
  revert hbase hidx hrd hvb hvi
  refine armLeaArithZextScrIns_cases hc'
    (Goal := fun base? idx rd ci clob saOut =>
      (∀ r, base? = some r → r ∉ armScratch) → idx ∉ armScratch → rd ∉ armScratch →
      (∀ r, base? = some r → GprHolds (armMach.getGpr s r) (.bits 64) vb) →
      GprHolds (armMach.getGpr s idx) (.bits 32) vi →
      let res : BitVec 64 :=
        (if base?.isSome then vb else 0#64) + (vi.setWidth 64 <<< shift) + disp.toBitVec
      _root_.Program.wp (emitClean ci) (fun s' =>
        GprHolds (armMach.getGpr s' rd) (.bits 64) res ∧ armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob ∧
        ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [rd] saOut) s')
        (fun _ _ => False) s)
    ?_ ?_ ?_ ?_ ?_
  · intro d ri h32 hd0 _ _ hrd _ hvi
    have hri : (s.regs.getXReg ri).toBitVec.setWidth 32 = vi := hvi.2
    rw [emitClean_cons, emitClean_nil]
    refine armWp_mono (armUbfmZextShiftDir_wp' d ri shift h32 s) fun _ hs' => ?_
    subst hs'; rw [hri]
    have h := armLeaWr_post (w := 64) (by decide) (res := vi.setWidth 64 <<< shift) hrd hsa
    rw [BitVec.setWidth_eq] at h
    exact ⟨by simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add,
      hd0, BitVec.add_zero] using h.1.holds, h.2.1, h.2.2.1, h.2.2.2⟩
  · intro d ri addDisp h32 hadd _ _ hrd _ hvi
    have hri : (s.regs.getXReg ri).toBitVec.setWidth 32 = vi := hvi.2
    rw [emitClean_cons, emitClean_cons, emitClean_nil]
    refine armWp_cons (armUbfmZextShiftDir_wp' d ri shift h32 s) ?_
    rintro s₁ rfl
    have hwp := armLeaArithScr_disp2_wp (.inr rfl) d
      (((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<< shift)
      (disp.toBitVec.setWidth 64) hadd hrd (by rw [BitVec.setWidth_eq, hri]) hsa
    refine armWp_mono hwp fun s' ⟨hg, hm, hfr, hsa'⟩ => ?_
    simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add,
      BitVec.setWidth_eq] using ⟨hg.holds, hm, hfr, hsa'⟩
  · intro d ri rb amt hamtNat hd0 _ _ hrd hvb hvi
    have hrb : (s.regs.getXReg rb).toBitVec = vb := by
      simpa only [GprHolds, armMach, get_reg, BitVec.setWidth_eq] using (hvb (.reg rb) rfl).2
    have hri : (s.regs.getXReg ri).toBitVec.setWidth 32 = vi := hvi.2
    rw [emitClean_cons, emitClean_nil]
    refine armWp_mono (armAddUxtwDir_wp d rb ri amt s) fun _ hs' => ?_
    subst hs'; rw [hrb, hri, hamtNat]
    have h := armLeaWr_post (w := 64) (by decide) (res := vb + (vi.setWidth 64 <<< shift)) hrd hsa
    rw [BitVec.setWidth_eq] at h
    exact ⟨by simpa only [Option.isSome_some, ↓reduceIte, hd0, BitVec.add_zero] using h.1.holds,
      h.2.1, h.2.2.1, h.2.2.2⟩
  · intro d ri rb sc addDisp hscShift hsaEq hadd _ _ hrd hvb hvi
    subst hsaEq
    have hrb : (s.regs.getXReg rb).toBitVec = vb := by
      simpa only [GprHolds, armMach, get_reg, BitVec.setWidth_eq] using (hvb (.reg rb) rfl).2
    have hri : (s.regs.getXReg ri).toBitVec.setWidth 32 = vi := hvi.2
    rcases hsa with ⟨sr, hsr, hmem, hregs, heval⟩; cases hsr
    have h16 : (s.regs.getXReg .X16).toBitVec.setWidth 64 = vb + (vi.setWidth 64 <<< shift) := by
      change get s (.reg .X16) =
        ScrAddr.eval (get s) (.idxShift true (.reg rb) (.reg ri) sc) at heval
      simpa only [ScrAddr.eval, hrb, hri, hscShift, get_reg, BitVec.setWidth_eq,
        ↓reduceIte] using heval
    have hwp := armLeaArithScr_disp_wp (.inr rfl) d .X16 (disp.toBitVec.setWidth 64) hadd hrd
      (Machine.Frame.refl armCondReads s armScratch [] maskNone) h16 rfl
      (saOut := some (.idxShift true (.reg rb) (.reg ri) sc))
      ⟨.reg .X16, rfl, hmem, hregs, heval⟩
    refine armWp_mono hwp fun s' ⟨hg, hm, hfr, hsa'⟩ => ?_
    simpa only [BitVec.setWidth_eq, Option.isSome_some, ↓reduceIte] using ⟨hg.holds, hm, hfr, hsa'⟩
  · intro d ri rb amt addDisp hamtNat hadd _ _ hrd hvb hvi
    have hrb : (s.regs.getXReg rb).toBitVec = vb := by
      simpa only [GprHolds, armMach, get_reg, BitVec.setWidth_eq] using (hvb (.reg rb) rfl).2
    simpa only [Option.isSome_some, ↓reduceIte] using
      armLeaZext_uxtw_disp_wp d rb ri amt disp hadd hrd hsa hrb hvi.2 hamtNat

public theorem armLeaArithZextScr_spec {fn h k sa base? idx shift disp rd c clob saOut vb vi s post}
    (hf : armGpr.leaArithZextScr? = some fn)
    (hc : fn sa base? idx shift disp rd = some (c, clob, saOut))
    (hbase : ∀ r, base? = some r → r ∉ armScratch) (hidx : idx ∉ armScratch) (hrd : rd ∉ armScratch)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hvb : ∀ r, base? = some r → GprHolds (armMach.getGpr s r) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi) :
    let res : BitVec 64 :=
      (if base?.isSome then vb else 0#64) + (vi.setWidth 64 <<< shift) + disp.toBitVec
    armMach.FallsTo armGpr.condReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits 64) res ∧ armMach.mem s' = armMach.mem s ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h; cases hf
  exact armFallsTo_of_wp
    (armWp_mono (armLeaArithZextScr_wp hc hbase hidx hrd hsa hvb hvi)
      fun _ ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h4⟩, h3⟩)

public theorem armLeaArithZextScr_noLab {sa base? idx shift disp rd c clob saOut}
    (hc : armLeaArithZextScr sa base? idx shift disp rd = some (c, clob, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  dsimp only [armLeaArithZextScr] at hc
  obtain ⟨⟨ci, cl', sa'⟩, _, h⟩ := Option.map_eq_some_iff.mp hc
  have h1 := (Prod.mk.inj h).1
  dsimp only at h1; rw [← h1]
  exact emitClean_noLab ci l


private theorem armLeaArith_to_scr {w : Nat} {base? : Option Reg} {idx : Reg} {sc : AddrScale}
    {disp : Int64} {rd : Reg} {c : List Directive} {clob : FlagMask}
    (hc : armGpr.leaArith w base? idx sc disp rd = some (c, clob)) :
    ∃ saOut, armLeaArithScr none w base? idx sc disp rd = some (c, clob, saOut) := by
  dsimp only [armGpr] at hc; unfold armLeaArith armLeaArithIns emitCleanPair at hc
  simp only [Option.map_map, Option.map_eq_some_iff] at hc
  rcases hc with ⟨⟨ci, cl', saOut⟩, hci, rfl, rfl⟩
  exact ⟨saOut, Option.map_eq_some_iff.mpr ⟨_, hci, rfl⟩⟩

public theorem armLeaArith_spec {h : Host} {k w : Nat} {base? : Option Reg} {idx : Reg}
    {sc : AddrScale} {disp : Int64} {rd : Reg} {c : List Directive} {clob : FlagMask}
    {vb vi : BitVec w} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armGpr.leaArith w base? idx sc disp rd = some (c, clob))
    (hbase : ∀ r, base? = some r → r ∉ armScratch) (hidx : idx ∉ armScratch) (hrd : rd ∉ armScratch)
    (hvb : ∀ r, base? = some r → GprHolds (armMach.getGpr s r) (.bits w) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits w) vi) :
    let res : BitVec w :=
      (if base?.isSome then vb else 0#w) + (vi <<< sc.shift) + disp.toBitVec.setWidth w
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
        armMach.mem s' = armMach.mem s) post := by
  obtain ⟨saOut, hscr⟩ := armLeaArith_to_scr hc_in
  exact (@armLeaArithScr_spec armLeaArithScr h k none w base? idx sc disp rd c clob
      saOut vb vi s post rfl hscr hbase hidx hrd trivial hvb hvi).conseq
    fun _ ⟨hg, _, hm, _⟩ _ => ⟨hg, hm⟩

public theorem armLeaArith_zero32 (_ : armGpr.zeroUpper32LeaArith = true) {h : Host} {k : Nat}
    {base? : Option Reg} {idx : Reg} {sc : AddrScale} {disp : Int64} {rd : Reg}
    {c : List Directive} {clob : FlagMask} {vb vi : BitVec 32} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armGpr.leaArith 32 base? idx sc disp rd = some (c, clob))
    (hbase : ∀ r, base? = some r → r ∉ armScratch) (hidx : idx ∉ armScratch) (hrd : rd ∉ armScratch)
    (hvb : ∀ r, base? = some r → GprHolds (armMach.getGpr s r) (.bits 32) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi) :
    let res : BitVec 32 :=
      (if base?.isSome then vb else 0#32) + (vi <<< sc.shift) + disp.toBitVec.setWidth 32
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => armMach.getGpr s' rd = res.setWidth 64 ∧ armMach.mem s' = armMach.mem s) post := by
  obtain ⟨saOut, hscr⟩ := armLeaArith_to_scr hc_in
  exact (@armLeaArithScr_spec armLeaArithScr h k none 32 base? idx sc disp rd c clob
      saOut vb vi s post rfl hscr hbase hidx hrd trivial hvb hvi).conseq
    fun _ ⟨_, hz, hm, _⟩ _ => ⟨hz rfl rfl, hm⟩

public theorem armLeaArith_noLab {w : Nat} {base? : Option Reg} {idx : Reg} {sc : AddrScale}
    {disp : Int64} {rd : Reg} {c : List Directive} {clob : FlagMask}
    (hc : armGpr.leaArith w base? idx sc disp rd = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab hc l

public theorem armLeaArithZext_wp [Host] (base? : Option Reg) (idx : Reg) (shift : Nat)
    (disp : Int64) (rd : Reg) {vb : BitVec 64} {vi : BitVec 32} {c : List Instr}
    {clob : FlagMask} {s : MachineData}
    (hc : armLeaArithZextIns base? idx shift disp rd = some (c, clob))
    (hbase : ∀ r, base? = some r → r ∉ armScratch) (hidx : idx ∉ armScratch)
    (hrd : rd ∉ armScratch)
    (hvb : ∀ r, base? = some r → GprHolds (armMach.getGpr s r) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi) :
    let res : BitVec 64 :=
      (if base?.isSome then vb else 0#64) + (vi.setWidth 64 <<< shift) + disp.toBitVec
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (armMach.getGpr s' rd) (.bits 64) res ∧ armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (rd :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only [armLeaArithZextIns] at hc
  obtain ⟨⟨ci, cl', saOut⟩, hci, hEq⟩ := Option.map_eq_some_iff.mp hc
  dsimp only at hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  have hscr : armLeaArithZextScr none base? idx shift disp rd =
      some (emitClean ci, cl', saOut) :=
    Option.map_eq_some_iff.mpr ⟨_, hci, rfl⟩
  exact armWp_mono (armLeaArithZextScr_wp hscr hbase hidx hrd trivial hvb hvi)
    fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩

public theorem armLeaArithZext_spec {h : Host} {k : Nat} {base? : Option Reg} {idx : Reg}
    {shift : Nat} {disp : Int64} {rd : Reg} {c : List Directive} {clob : FlagMask}
    {vb : BitVec 64} {vi : BitVec 32} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armLeaArithZext base? idx shift disp rd = some (c, clob))
    (hbase : ∀ r, base? = some r → r ∉ armScratch) (hidx : idx ∉ armScratch)
    (hrd : rd ∉ armScratch)
    (hvb : ∀ r, base? = some r → GprHolds (armMach.getGpr s r) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi) :
    let res : BitVec 64 :=
      (if base?.isSome then vb else 0#64) + (vi.setWidth 64 <<< shift) + disp.toBitVec
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits 64) res ∧
        armMach.mem s' = armMach.mem s) post := by
  unfold armLeaArithZext armLeaArithZextIns emitCleanPair at hc_in
  simp only [Option.map_map, Option.map_eq_some_iff] at hc_in
  rcases hc_in with ⟨⟨ci, cl', saOut⟩, hci, rfl, rfl⟩
  have hscr : armLeaArithZextScr none base? idx shift disp rd =
      some (emitClean ci, cl', saOut) :=
    Option.map_eq_some_iff.mpr ⟨_, hci, rfl⟩
  exact (@armLeaArithZextScr_spec armLeaArithZextScr h k none base? idx shift disp rd
      (emitClean ci) cl' saOut vb vi s post rfl hscr hbase hidx hrd trivial hvb hvi).conseq
    fun _ ⟨hg, hm, _⟩ _ => ⟨hg, hm⟩

public theorem armLeaArithZext_noLab {base? : Option Reg} {idx : Reg} {shift : Nat}
    {disp : Int64} {rd : Reg} {c : List Directive} {clob : FlagMask}
    (hc : armLeaArithZext base? idx shift disp rd = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab hc l

/-! ## `PureB` Bounds for `armMulHi` and `armLeaArith*` -/

public theorem armMulHi_pureB {isSigned n pa pb rd c cl}
    (h : armMulHi isSigned n pa pb rd = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (n := 10) fun _ _ h1 => by
    dsimp only [armMulHiIns] at h1; split at h1; · cases h1
    cases rd <;> cases isSigned <;> pure_ins h1

private theorem armSubsR_pure (w : RegWidth) (s1 s2 : XReg) :
    isPureInstr (armIselInsI (Operation.SUBS_s (xzr w) (zr s1 w) (sh s2))) = true := by
  cases w <;> rfl

private theorem armAddSLsl_pure (w : RegWidth) (d rb ri : XReg) (amt : Int64) :
    isPureInstr (armIselInsI (Operation.ADD_s (zr d w) (zr rb w)
      { reg := zr ri w, amount := amt, shift := ShiftType.LSL })) = true := by
  cases w <;> rfl

private theorem armOrrR_pure (w : RegWidth) (d ri : XReg) :
    isPureInstr (armIselInsI (Operation.ORR_s (zr d w) (xzr w) (sh ri))) = true := by
  cases w <;> rfl

private theorem armUbfm_pure (w : RegWidth) (d ri : XReg) (immr imms : Nat) :
    isPureInstr (armIselInsI (Operation.UBFM (zr d w) (zr ri w) immr imms)) = true := by
  cases w <;> rfl

private theorem armAddUxtwI_pure (d rb : Reg) (ri : XReg) (amt : ExtendAmount) :
    isPureInstr (armAddUxtwI d rb ri amt) = true := by
  cases d <;> cases rb <;> rfl

macro_rules
  | `(tactic| pure_instr) => `(tactic| (
      first
      | exact armSubsR_pure _ _ _
      | exact armAddSLsl_pure _ _ _ _
      | exact armOrrR_pure _ _ _
      | exact armUbfm_pure _ _ _ _
      | exact armAddUxtwI_pure _ _ _ _))

private theorem armLeaArithScrIns_pure {sa w base? idx sc disp rd ci cl sa'}
    (h : armLeaArithScrIns sa w base? idx sc disp rd = some (ci, cl, sa')) :
    PureIns 2 ci :=
  armLeaArithScrIns_cases h (Goal := fun _ _ _ ci _ _ => PureIns 2 ci)
    (fun _ _ _ _ _ => (PureIns.single (armAddSLsl_pure _ _ _ _ _)).mono (by decide))
    (fun _ _ _ _ _ _ hadd => (PureIns.single (armAddSubImmI?_pure hadd)).mono (by decide))
    (fun _ _ _ _ _ hadd => PureIns.two (armAddSLsl_pure _ _ _ _ _) (armAddSubImmI?_pure hadd))
    (fun _ _ _ _ _ => (PureIns.single (armOrrR_pure _ _ _)).mono (by decide))
    (fun _ _ _ _ _ hadd => (PureIns.single (armAddSubImmI?_pure hadd)).mono (by decide))
    (fun _ _ _ _ => (PureIns.single (armUbfm_pure _ _ _ _ _)).mono (by decide))
    (fun _ _ _ _ hadd => PureIns.two (armUbfm_pure _ _ _ _ _) (armAddSubImmI?_pure hadd))

public theorem armLeaArithScr_pureB {sa w base? idx sc disp rd ci cl sa'}
    (h : armLeaArithScr sa w base? idx sc disp rd = some (ci, cl, sa')) :
    PureB ci :=
  PureB.of_map3 h fun _ _ _ => armLeaArithScrIns_pure

public theorem armLeaArith_pureB {w base? idx sc disp rd ci cl}
    (h : armLeaArith w base? idx sc disp rd = some (ci, cl)) :
    PureB ci :=
  PureB.of_emitCleanPair h fun _ _ hc => by
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨_, _, _⟩, h1, h2⟩
    cases h2; exact armLeaArithScrIns_pure h1

private theorem armLeaArithZextScrIns_pure {sa base? idx shift disp rd ci cl sa'}
    (h : armLeaArithZextScrIns sa base? idx shift disp rd = some (ci, cl, sa')) :
    PureIns 2 ci :=
  armLeaArithZextScrIns_cases h (Goal := fun _ _ _ ci _ _ => PureIns 2 ci)
    (fun _ _ _ _ => (PureIns.single (by split <;> rfl)).mono (by decide))
    (fun _ _ _ _ hadd => PureIns.two (by split <;> rfl) (armAddSubImmI?_pure hadd))
    (fun _ _ _ _ _ _ => (PureIns.single (armAddUxtwI_pure _ _ _ _)).mono (by decide))
    (fun _ _ _ _ _ _ _ hadd => (PureIns.single (armAddSubImmI?_pure hadd)).mono (by decide))
    (fun _ _ _ _ _ _ hadd => PureIns.two (armAddUxtwI_pure _ _ _ _) (armAddSubImmI?_pure hadd))

public theorem armLeaArithZextScr_pureB {sa base? idx shift disp rd ci cl sa'}
    (h : armLeaArithZextScr sa base? idx shift disp rd = some (ci, cl, sa')) :
    PureB ci :=
  PureB.of_map3 h fun _ _ _ => armLeaArithZextScrIns_pure

public theorem armLeaArithZext_pureB {base? idx shift disp rd ci cl}
    (h : armLeaArithZext base? idx shift disp rd = some (ci, cl)) :
    PureB ci :=
  PureB.of_emitCleanPair h fun _ _ hc => by
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨_, _, _⟩, h1, h2⟩
    cases h2; exact armLeaArithZextScrIns_pure h1

end LeanQbe.T.Arm64
