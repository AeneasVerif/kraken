module

public import LeanQbe.T.Arm64.IselLemmas3a

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 3 (`armOpScr`, `armLeaArith*`, `PureB`)

Scratch-preserving fallback `armOpScr_keep_fallsTo`, scratch-aware ALU/compare/select specs,
`armLeaArith*` proofs, and `PureB` bounds, re-exporting `LeanQbe.T.Arm64.IselLemmas3a`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open LeanQbe.T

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


private theorem armOpScr_keep_shift_fallsTo {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
    {rs : List Ty} (hrs : rs = [.bits n])
    {code : OpCode [.bits n, .bits n] rs}
    {pas : Tup (PArg Reg Empty ArmCond) [.bits n, .bits n]}
    (d : XReg) {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint}
    (hdstEq : dsts = hrs ▸ ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]))
    {ci : List Instr} {clob : FlagMask} {vs : Tup Val [.bits n, .bits n]}
    {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hsk : code = hrs ▸ OpCode.shl (.bits n) ∨ code = hrs ▸ OpCode.lshr (.bits n) ∨
      code = hrs ▸ OpCode.ashr (.bits n))
    (hkeep : armKeepScr code pas = true)
    (hc : armOpIns code pas dsts vh = some (ci, clob))
    (hdsts : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k (emitClean ci)
      (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            armZeroExtOp code pas dsts = true →
            AbiGprHolds (armMach.getGpr s' rd) t0 (ht ▸ rvs).1)) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scr s' ∧
        armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16)) post := by
  letI := h; subst hrs; subst hdstEq
  rcases hsk with rfl | rfl | rfl
  all_goals
    have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    cases pa with
    | vec vr => exact vr.elim
    | imm _ => cases hkeep
    | gpr r => cases r with | SP => cases hkeep | reg ra =>
      cases pb with
      | vec vr => exact vr.elim
      | gpr _ => cases hkeep
      | imm cb =>
        have hn : n ∈ [8, 16, 32, 64] := by
          change [8, 16, 32, 64].contains n = true at hkeep
          simp only [List.contains_eq_mem, decide_eq_true_eq] at hkeep
          exact hkeep
        have hn64 := mem_armWidths_le_64 hn
        have hnw := mem_armWidths_le_armWidth hn
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        have hcb : cb = vb := hpb
        have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
        rcases mem_armWidths hn with rfl | rfl | rfl | rfl
        · -- n = 8
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          have hra32 : ((s.regs.getXReg ra).toBitVec.setWidth 32).setWidth 8 = va := by
            rwa [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
          first
          | (by_cases hamt0 : (cb.toNat % 8 == 0) = true
             · simp only [hamt0, ↓reduceIte]
               have hz : vb.toNat % 8 = 0 := by rw [← hcb]; exact beq_iff_eq.mp hamt0
               exact armKeepFinBits rfl d _ rfl (rv := va <<< (vb.toNat % 8))
                 (armWrDst_scr_of_eq hn64 d hdS hscr
                 (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp .W32 d ra s)
                 (by simp only [RegWidth.bits, MemWidth.bits]
                     rw [BitVec.setWidth_setWidth_of_le _ hn64, hra32, hz, BitVec.shiftLeft_zero])
                 (fun h => by cases h)) (fun hz => by cases hz)
                 (by
                   dsimp only [OpCode.wp, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
                   simpa using hwp)
             · simp only [hamt0, Bool.false_eq_true, ↓reduceIte]
               have hamt : cb.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
               have hpos : 0 < cb.toNat % 8 :=
                 Nat.pos_of_ne_zero fun h => hamt0 (beq_iff_eq.mpr h)
               exact armKeepFinBits rfl d _ rfl (rv := va <<< (vb.toNat % 8))
                 (armWrDst_scr_of_eq hn64 d hdS hscr
                 (by rw [emitClean_cons, emitClean_nil]
                     have hmod : (32 - cb.toNat % 8) % 32 = 32 - cb.toNat % 8 :=
                       Nat.mod_eq_of_lt (by omega)
                     exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
                       simp only [t_step_simp]
                       have hubfm := evalUBFM_lsl (w := .W32)
                         ((s.regs.getXReg ra).toBitVec.setWidth 32) (by omega : cb.toNat % 8 < 32)
                       simp only [RegWidth.bits, MemWidth.bits, hmod] at hubfm
                       rw [hubfm]; exact hk _ rfl)
                 (by simp only [BitVec.setWidth_setWidth_of_le _ hn64, hcb]
                     apply BitVec.eq_of_getLsbD_eq; intro i hi
                     simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi,
                       show i < 32 by omega, decide_true, Bool.true_and]
                     by_cases hlt : i < vb.toNat % 8
                     · simp [hlt]
                     · have hbi := congrArg (fun z => z.getLsbD (i - vb.toNat % 8)) hra32
                       simp only [BitVec.getLsbD_setWidth, show i - vb.toNat % 8 < 8 by omega,
                         decide_true, Bool.true_and] at hbi
                       simp [hlt, hbi])
                 (fun h => by cases h)) (fun hz => by cases hz)
                 (by
                   dsimp only [OpCode.wp, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
                   simpa using hwp))
          | (refine armKeepFin1 rfl d _ rfl (rv := va >>> (vb.toNat % 8))
               (armWp_mono (by
                 rw [emitClean_cons, emitClean_nil]
                 exact armDirFallsTo_wp (Q := fun s' =>
                   s' = wr s d ((va >>> (cb.toNat % 8)).setWidth 64))
                   fun {_} p next jmp Q hk => by
                     simp only [t_step_simp]
                     rw [ubfm_lshr_subword (Or.inl rfl) _ hra32 (Nat.mod_lt _ (by decide)),
                       ← setWidth64_of_zext (by decide : 8 ≤ 32)]
                     exact hk _ rfl) ?_) (by
                   dsimp only [OpCode.wp, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
                   simpa using hwp)
             rintro s' rfl
             exact ⟨⟨hn64, by dsimp only [armMach]; rw [get_wr_same,
               BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, hcb]⟩,
               fun _ => ⟨hn64, by dsimp only [armMach]; rw [get_wr_same, hcb]⟩,
               rfl, frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩)
          | (exact armKeepFinBits rfl d _ rfl (rv := va.sshiftRight (vb.toNat % 8))
              (armWrDst_scr_of_eq hn64 d hdS hscr
                (by rw [emitClean_cons, emitClean_nil]
                    exact armDirFallsTo_wp (Q := fun s' =>
                      s' = wr s d ((evalSBFM (w := .W32) ((s.regs.getXReg ra).toBitVec.setWidth 32)
                        (cb.toNat % 8) (8 - 1)).setWidth 64))
                      fun {_} p next jmp Q hk => by simp only [t_step_simp]; exact hk _ rfl)
                (by rw [BitVec.setWidth_setWidth_of_le _ hn64,
                  sbfm_ashr_subword (Or.inl rfl) _ hra32 (Nat.mod_lt _ (by decide)), hcb])
                (fun h => by cases h)) (fun hz => by cases hz)
              (by
                dsimp only [OpCode.wp, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
                simpa using hwp))
        · -- n = 16
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          have hra32 : ((s.regs.getXReg ra).toBitVec.setWidth 32).setWidth 16 = va := by
            rwa [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32)]
          first
          | (by_cases hamt0 : (cb.toNat % 16 == 0) = true
             · simp only [hamt0, ↓reduceIte]
               have hz : vb.toNat % 16 = 0 := by rw [← hcb]; exact beq_iff_eq.mp hamt0
               exact armKeepFinBits rfl d _ rfl (rv := va <<< (vb.toNat % 16))
                 (armWrDst_scr_of_eq hn64 d hdS hscr
                 (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp .W32 d ra s)
                 (by simp only [RegWidth.bits, MemWidth.bits]
                     rw [BitVec.setWidth_setWidth_of_le _ hn64, hra32, hz, BitVec.shiftLeft_zero])
                 (fun h => by cases h)) (fun hz => by cases hz)
                 (by
                   dsimp only [OpCode.wp, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
                   simpa using hwp)
             · simp only [hamt0, Bool.false_eq_true, ↓reduceIte]
               have hamt : cb.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
               have hpos : 0 < cb.toNat % 16 :=
                 Nat.pos_of_ne_zero fun h => hamt0 (beq_iff_eq.mpr h)
               exact armKeepFinBits rfl d _ rfl (rv := va <<< (vb.toNat % 16))
                 (armWrDst_scr_of_eq hn64 d hdS hscr
                 (by rw [emitClean_cons, emitClean_nil]
                     have hmod : (32 - cb.toNat % 16) % 32 = 32 - cb.toNat % 16 :=
                       Nat.mod_eq_of_lt (by omega)
                     exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
                       simp only [t_step_simp]
                       have hubfm := evalUBFM_lsl (w := .W32)
                         ((s.regs.getXReg ra).toBitVec.setWidth 32) (by omega : cb.toNat % 16 < 32)
                       simp only [RegWidth.bits, MemWidth.bits, hmod] at hubfm
                       rw [hubfm]; exact hk _ rfl)
                 (by simp only [BitVec.setWidth_setWidth_of_le _ hn64, hcb]
                     apply BitVec.eq_of_getLsbD_eq; intro i hi
                     simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi,
                       show i < 32 by omega, decide_true, Bool.true_and]
                     by_cases hlt : i < vb.toNat % 16
                     · simp [hlt]
                     · have hbi := congrArg (fun z => z.getLsbD (i - vb.toNat % 16)) hra32
                       simp only [BitVec.getLsbD_setWidth, show i - vb.toNat % 16 < 16 by omega,
                         decide_true, Bool.true_and] at hbi
                       simp [hlt, hbi])
                 (fun h => by cases h)) (fun hz => by cases hz)
                 (by
                   dsimp only [OpCode.wp, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
                   simpa using hwp))
          | (refine armKeepFin1 rfl d _ rfl (rv := va >>> (vb.toNat % 16))
               (armWp_mono (by
                 rw [emitClean_cons, emitClean_nil]
                 exact armDirFallsTo_wp (Q := fun s' =>
                   s' = wr s d ((va >>> (cb.toNat % 16)).setWidth 64))
                   fun {_} p next jmp Q hk => by
                     simp only [t_step_simp]
                     rw [ubfm_lshr_subword (Or.inr rfl) _ hra32 (Nat.mod_lt _ (by decide)),
                       ← setWidth64_of_zext (by decide : 16 ≤ 32)]
                     exact hk _ rfl) ?_) (by
                   dsimp only [OpCode.wp, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
                   simpa using hwp)
             rintro s' rfl
             exact ⟨⟨hn64, by dsimp only [armMach]; rw [get_wr_same,
               BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, hcb]⟩,
               fun _ => ⟨hn64, by dsimp only [armMach]; rw [get_wr_same, hcb]⟩,
               rfl, frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩)
          | (exact armKeepFinBits rfl d _ rfl (rv := va.sshiftRight (vb.toNat % 16))
              (armWrDst_scr_of_eq hn64 d hdS hscr
                (by rw [emitClean_cons, emitClean_nil]
                    exact armDirFallsTo_wp (Q := fun s' =>
                      s' = wr s d ((evalSBFM (w := .W32) ((s.regs.getXReg ra).toBitVec.setWidth 32)
                        (cb.toNat % 16) (16 - 1)).setWidth 64))
                      fun {_} p next jmp Q hk => by simp only [t_step_simp]; exact hk _ rfl)
                (by rw [BitVec.setWidth_setWidth_of_le _ hn64,
                  sbfm_ashr_subword (Or.inr rfl) _ hra32 (Nat.mod_lt _ (by decide)), hcb])
                (fun h => by cases h)) (fun hz => by cases hz)
              (by
                dsimp only [OpCode.wp, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
                simpa using hwp))
        · -- n = 32
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          by_cases hamt0 : (cb.toNat % 32 == 0) = true
          · simp only [hamt0, ↓reduceIte]
            have hz : vb.toNat % 32 = 0 := by rw [← hcb]; exact beq_iff_eq.mp hamt0
            exact armKeepFinBits rfl d _ rfl (rv := va) (armWrDst_scr_of_eq hn64 d hdS hscr
              (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp .W32 d ra s)
              (by simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64,
                BitVec.setWidth_eq, hra])
              (fun _ => by simp only [RegWidth.bits, MemWidth.bits, hra]))
              (fun _ => rfl) (by
                dsimp only [OpCode.wp, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
                simpa [hz] using hwp)
          · simp only [hamt0, Bool.false_eq_true, ↓reduceIte]
            first
            | exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
                (by rw [emitClean_cons, emitClean_nil]
                    exact armShiftImmDir_wp .shl .W32 d ra (cb.toNat % 32)
                      (Nat.mod_lt _ (by decide)) s)
                (by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb,
                  BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]; rfl)
                (fun _ => by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb]; rfl))
                (fun _ => rfl) hwp
            | exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
                (by rw [emitClean_cons, emitClean_nil]
                    exact armShiftImmDir_wp .lshr .W32 d ra (cb.toNat % 32)
                      (Nat.mod_lt _ (by decide)) s)
                (by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb,
                  BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]; rfl)
                (fun _ => by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb]; rfl))
                (fun _ => rfl) hwp
            | exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
                (by rw [emitClean_cons, emitClean_nil]
                    exact armShiftImmDir_wp .ashr .W32 d ra (cb.toNat % 32)
                      (Nat.mod_lt _ (by decide)) s)
                (by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb,
                  BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]; rfl)
                (fun _ => by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb]; rfl))
                (fun _ => rfl) hwp
        · -- n = 64
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          by_cases hamt0 : (cb.toNat % 64 == 0) = true
          · simp only [hamt0, ↓reduceIte]
            have hz : vb.toNat % 64 = 0 := by rw [← hcb]; exact beq_iff_eq.mp hamt0
            exact armKeepFinBits rfl d _ rfl (rv := va) (armWrDst_scr_of_eq hn64 d hdS hscr
              (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp .W64 d ra s)
              (by rw [BitVec.setWidth_eq] at hra; simp only [RegWidth.bits, MemWidth.bits,
                BitVec.setWidth_eq, hra])
              (fun h => by cases h)) (fun hz => by cases hz)
              (by
                dsimp only [OpCode.wp, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
                simpa [hz] using hwp)
          · simp only [hamt0, Bool.false_eq_true, ↓reduceIte]
            first
            | exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
                (by rw [emitClean_cons, emitClean_nil]
                    exact armShiftImmDir_wp .shl .W64 d ra (cb.toNat % 64)
                      (Nat.mod_lt _ (by decide)) s)
                (by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb,
                  BitVec.setWidth_eq, BitVec.setWidth_eq]; rfl)
                (fun h => by cases h)) (fun hz => by cases hz) hwp
            | exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
                (by rw [emitClean_cons, emitClean_nil]
                    exact armShiftImmDir_wp .lshr .W64 d ra (cb.toNat % 64)
                      (Nat.mod_lt _ (by decide)) s)
                (by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb,
                  BitVec.setWidth_eq, BitVec.setWidth_eq]; rfl)
                (fun h => by cases h)) (fun hz => by cases hz) hwp
            | exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
                (by rw [emitClean_cons, emitClean_nil]
                    exact armShiftImmDir_wp .ashr .W64 d ra (cb.toNat % 64)
                      (Nat.mod_lt _ (by decide)) s)
                (by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb,
                  BitVec.setWidth_eq, BitVec.setWidth_eq]; rfl)
                (fun h => by cases h)) (fun hz => by cases hz) hwp

private theorem armOpIns_copy_bits_inv {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)}
    {d : XReg} {vh : VariantHint} {ci : List Instr} {clob : FlagMask}
    (hc : armOpIns (.copy (.bits n)) (pa, ()) (.gpr (.reg d), ()) vh = some (ci, clob)) :
    n ∈ [8, 16, 32, 64] ∧ armCopyBitsIns n pa d = some (ci, clob) := by
  change (if [8, 16, 32, 64].contains n = true then armCopyBitsIns n pa d else none) = _ at hc
  cases hn : [8, 16, 32, 64].contains n
  · rw [hn] at hc; cases hc
  · rw [hn] at hc
    exact ⟨by simp only [List.contains_eq_mem, decide_eq_true_eq] at hn; exact hn, hc⟩

private theorem armOpIns_bitcast_bits_inv {m : Nat}
    {hsz : (Ty.bits m).size = (Ty.bits m).size}
    {pa : PArg Reg Empty ArmCond (.bits m)} {d : XReg} {vh : VariantHint}
    {ci : List Instr} {clob : FlagMask}
    (hc : armOpIns (.bitcast (.bits m) (.bits m) hsz) (pa, ()) (.gpr (.reg d), ()) vh =
      some (ci, clob)) :
    m ∈ [8, 16, 32, 64] ∧ armCopyBitsIns m pa d = some (ci, clob) := by
  change (if ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains m) = true
    then armCopyBitsIns m pa d else none) = _ at hc
  cases hn : [8, 16, 32, 64].contains m
  · rw [hn] at hc; cases hc
  · rw [hn] at hc
    exact ⟨by simp only [List.contains_eq_mem, decide_eq_true_eq] at hn; exact hn, hc⟩

private theorem armZextOpIns_le3 {m n : Nat} {pa : PArg Reg Empty ArmCond (.bits m)} {d : XReg}
    {ci : List Instr} {clob : FlagMask} (hc : armZextOpIns m n pa d = some (ci, clob)) : m ≤ n := by
  dsimp only [armZextOpIns] at hc
  cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble m n)
  · rw [hok] at hc; cases hc
  · exact Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hok).2

private theorem armSextOpIns_bounds3 {m n : Nat} {pa : PArg Reg Empty ArmCond (.bits m)} {d : XReg}
    {ci : List Instr} {clob : FlagMask} (hc : armSextOpIns m n pa d = some (ci, clob)) :
    n ∈ [8, 16, 32, 64] ∧ m ≤ n := by
  dsimp only [armSextOpIns] at hc
  cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble m n)
  · rw [hok] at hc; cases hc
  · simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, Nat.le_of_ble_eq_true hok.2⟩

private theorem armTruncOpIns_bounds3 {m n : Nat} {pa : PArg Reg Empty ArmCond (.bits m)} {d : XReg}
    {ci : List Instr} {clob : FlagMask} (hc : armTruncOpIns m n pa d = some (ci, clob)) :
    n ∈ [8, 16, 32, 64] ∧ n ≤ m := by
  dsimp only [armTruncOpIns] at hc
  cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble n m)
  · rw [hok] at hc; cases hc
  · simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, Nat.le_of_ble_eq_true hok.2⟩

private theorem armOpIns_neg_bits_inv {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)}
    {d : XReg} {vh : VariantHint} {ci : List Instr} {clob : FlagMask}
    (hc : armOpIns (.neg (.bits n)) (pa, ()) (.gpr (.reg d), ()) vh = some (ci, clob)) :
    n ∈ [8, 16, 32, 64] ∧
      (match pa with
        | .imm c => some (armMovImmI d ((-c).setWidth 64), maskNone)
        | .gpr (.reg r) =>
          let w := armWidthOf n
          some ([armIselInsI (.SUB_s (zr d w) (xzr w) (sh r))], maskNone)
        | .gpr .SP => none) = some (ci, clob) := by
  cases hn : [8, 16, 32, 64].contains n
  · exfalso
    cases pa with
    | vec vr => exact vr.elim
    | imm c =>
      change (if ![8, 16, 32, 64].contains n = true then none else _) = _ at hc
      rw [hn] at hc; cases hc
    | gpr r => cases r with
      | SP =>
        change (if ![8, 16, 32, 64].contains n = true then none else none) = _ at hc
        rw [hn] at hc; cases hc
      | reg rx =>
        change (if ![8, 16, 32, 64].contains n = true then none else _) = _ at hc
        rw [hn] at hc; cases hc
  · have hnMem : n ∈ [8, 16, 32, 64] := by
      simp only [List.contains_eq_mem, decide_eq_true_eq] at hn; exact hn
    refine ⟨hnMem, ?_⟩
    rcases mem_armWidths hnMem with rfl | rfl | rfl | rfl
    all_goals cases pa with
      | vec vr => exact vr.elim
      | imm _ => exact hc
      | gpr r => cases r with | SP => exact hc | reg _ => exact hc

private theorem armOpIns_not_bits_inv {n : Nat} {pa : PArg Reg Empty ArmCond (.bits n)}
    {d : XReg} {vh : VariantHint} {ci : List Instr} {clob : FlagMask}
    (hc : armOpIns (.not (.bits n)) (pa, ()) (.gpr (.reg d), ()) vh = some (ci, clob)) :
    n ∈ [8, 16, 32, 64] ∧
      (match pa with
        | .imm c => some (armMovImmI d ((~~~c).setWidth 64), maskNone)
        | .gpr (.reg r) =>
          let w := armWidthOf n
          some ([armIselInsI (.ORN_s (zr d w) (xzr w) (sh r))], maskNone)
        | .gpr .SP => none) = some (ci, clob) := by
  cases hn : [8, 16, 32, 64].contains n
  · exfalso
    cases pa with
    | vec vr => exact vr.elim
    | imm c =>
      change (if ![8, 16, 32, 64].contains n = true then none else _) = _ at hc
      rw [hn] at hc; cases hc
    | gpr r => cases r with
      | SP =>
        change (if ![8, 16, 32, 64].contains n = true then none else none) = _ at hc
        rw [hn] at hc; cases hc
      | reg rx =>
        change (if ![8, 16, 32, 64].contains n = true then none else _) = _ at hc
        rw [hn] at hc; cases hc
  · have hnMem : n ∈ [8, 16, 32, 64] := by
      simp only [List.contains_eq_mem, decide_eq_true_eq] at hn; exact hn
    refine ⟨hnMem, ?_⟩
    rcases mem_armWidths hnMem with rfl | rfl | rfl | rfl
    all_goals cases pa with
      | vec vr => exact vr.elim
      | imm _ => exact hc
      | gpr r => cases r with | SP => exact hc | reg _ => exact hc

private theorem armZeroExtOp_and_width3 {n : Nat} {pa pb : PArg Reg Empty ArmCond (.bits n)}
    {d : XReg}
    (hz : armZeroExtOp (.and (.bits n)) (pa, pb, ()) (.gpr (.reg d), ()) = true)
    (h32 : n ≠ 32) : n = 8 ∨ n = 16 := by
  by_cases h8 : n = 8
  · exact Or.inl h8
  · by_cases h16 : n = 16
    · exact Or.inr h16
    · exfalso
      change (n == 32 || ((n == 8 || n == 16) && _)) = true at hz
      rw [beq_false_of_ne h32, beq_false_of_ne h8, beq_false_of_ne h16] at hz
      cases hz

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
  cases code with
  | copy t =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · cases t with
      | bool =>
        have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
        rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨b, ⟨⟩⟩
        cases pa with
        | vec vr => exact vr.elim
        | gpr r => cases r with | SP => cases hc | reg rx =>
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          refine armKeepFin1 rfl d _ rfl (armWp_mono (by
            rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp .W32 d rx s) ?_) hwp
          rintro s' rfl
          refine ⟨?_, (fun hz => by cases hz), rfl,
            frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
          simpa [Machine.PDstHolds, GprHolds, get_wr_same, RegWidth.bits, MemWidth.bits,
            BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
            BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)] using
            (by simpa [Machine.PArgHolds, GprHolds, get_reg] using trel1_inv hrel :
              (s.regs.getXReg rx).toBitVec.setWidth 8 = BitVec.ofNat 8 b.toNat)
        | imm cb =>
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          have hcb : cb = b := trel1_inv hrel; subst hcb
          refine armKeepFin1 rfl d _ rfl
            (armWp_mono (armMovImm_wp d (BitVec.ofNat 64 cb.toNat) s) ?_) hwp
          rintro s' rfl
          exact ⟨by simp [GprHolds, get_wr_same],
            fun _ => abiGprHolds_bool_01' (get_wr_same s d _), rfl,
            frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
        | flag cond =>
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          have hpc : cond.interp s.status = b := trel1_inv hrel
          refine armKeepFin1 rfl d _ rfl (armWp_mono (by
            rw [emitClean_cons, emitClean_nil]; exact armCset64_wp d cond s) ?_) hwp
          rintro s' rfl
          exact ⟨by simp [GprHolds, get_wr_same, hpc],
            fun _ => abiGprHolds_bool_01' (by simp [get_wr_same, hpc]), rfl,
            frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
      | bits n =>
        have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
        rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
        obtain ⟨hn, hcb⟩ := armOpIns_copy_bits_inv hc
        have hn64 := mem_armWidths_le_64 hn; have hnw := mem_armWidths_le_armWidth hn
        cases pa with
        | vec vr => exact vr.elim
        | imm cv =>
          rcases Option.some.inj hcb with ⟨rfl, rfl⟩
          have hcv : cv = va := trel1_inv hrel; subst hcv
          refine armKeepFin1 rfl d _ rfl (armWp_mono (armMovImm_wp d (cv.setWidth 64) s) ?_) hwp
          rintro s' rfl
          exact ⟨⟨hn64, by
              dsimp only [armMach]
              rw [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]⟩,
            fun _ => ⟨hn64, get_wr_same s d _⟩, rfl, frame_wr d _ List.mem_cons_self maskNone,
            scrOk_wr_nonScr hscr hdS⟩
        | gpr r => cases r with | SP => cases hcb | reg rx =>
          rcases Option.some.inj hcb with ⟨rfl, rfl⟩
          have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using (trel1_inv hrel).2
          have h32 :
              armZeroExtOp (.copy (.bits n)) (.gpr (.reg rx), ()) (.gpr (.reg d), ()) = true →
              n = 32 := fun hz => by
            rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> first | rfl | cases hz
          exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
            (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp (armWidthOf n) d rx s)
            (by
              rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw, hrx])
            (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])) h32 hwp
      | float _ | pair _ _ => cases hc
    · cases t <;> cases hc
    · cases hc
  | bitcast t u htu =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · cases t <;> cases u <;> try cases hc
      rename_i m n; have hmn : m = n := htu; subst hmn
      have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      obtain ⟨hok, hcb⟩ := armOpIns_bitcast_bits_inv hc
      have hn64 := mem_armWidths_le_64 hok; have hnw := mem_armWidths_le_armWidth hok
      have hwp' : P (va, ()) := by dsimp only [OpCode.wp, toBits, ofBits] at hwp; simpa using hwp
      have h32 : armZeroExtOp (.bitcast (.bits m) (.bits m) htu) (pa, ())
          (.gpr (.reg d), ()) = true → m = 32 := fun hz => by
        rcases mem_armWidths hok with rfl | rfl | rfl | rfl <;> first | rfl | cases hz
      cases pa with
      | vec vr => exact vr.elim
      | imm cv =>
        rcases Option.some.inj hcb with ⟨rfl, rfl⟩
        have hcv : cv = va := trel1_inv hrel; subst hcv
        exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
          (armMovImm_wp d (cv.setWidth 64) s)
          (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
          (fun hn32 => by subst hn32; rfl)) h32 hwp'
      | gpr r => cases r with | SP => cases hcb | reg rx =>
        rcases Option.some.inj hcb with ⟨rfl, rfl⟩
        have hrx : (s.regs.getXReg rx).toBitVec.setWidth m = va := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using (trel1_inv hrel).2
        exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
          (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp (armWidthOf m) d rx s)
          (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw, hrx])
          (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])) h32 hwp'
    · cases t <;> cases u <;> cases hc
    · cases t <;> cases hc
  | zext m n =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      exact armKeepFin1 rfl d _ rfl
        (armWp_mono (armZextOp_scr_wp pa d hdS hc (trel1_inv hrel) (armZextOpIns_le3 hc) hscr)
          fun _ ⟨hg, habi, hm, hfr, hsc⟩ => ⟨hg, fun _ => habi, hm, hfr, hsc⟩) hwp
    · cases hc
  | ofBool n =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨b, ⟨⟩⟩
      exact armKeepFin1 rfl d _ rfl
        (armWp_mono (armOfBoolOp_scr_wp pa d hdS hc (trel1_inv hrel) hscr)
          fun _ ⟨hg, habi, hm, hfr, hsc⟩ => ⟨hg, fun _ => habi, hm, hfr, hsc⟩) hwp
    · cases hc
  | sext m n =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      obtain ⟨hn, hmn⟩ := armSextOpIns_bounds3 hc
      exact armKeepFinBits rfl d _ rfl (armSextOp_scr_wp pa d hdS hc (trel1_inv hrel) hmn hscr)
        (fun hz => by rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> first | rfl | cases hz)
        hwp
    · cases hc
  | trunc m n =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      obtain ⟨hn, hnm⟩ := armTruncOpIns_bounds3 hc
      have hn64 := mem_armWidths_le_64 hn
      exact armKeepFin1 rfl d _ rfl
        (armWp_mono (armTruncOp_scr_wp pa d hdS hc (trel1_inv hrel) hnm hscr)
          fun _ ⟨hg, habi, hm, hfr, hsc⟩ =>
            ⟨hg, fun hz => ⟨hn64, habi (by
              change (n == 32 || ((n == 8 || n == 16) &&
                armHasNoGprArg (sig := [.bits m]) (pa, ()))) = true at hz
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hz
              exact hz.elim Or.inl fun ⟨_, hnog⟩ => Or.inr hnog)⟩, hm, hfr, hsc⟩)
        hwp
    · cases hc
  | neg t =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · cases t with
      | bits n =>
        have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
        rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
        obtain ⟨hn, hc'⟩ := armOpIns_neg_bits_inv hc
        have hn64 := mem_armWidths_le_64 hn; have hnw := mem_armWidths_le_armWidth hn
        have h32 : armZeroExtOp (.neg (.bits n)) (pa, ()) (.gpr (.reg d), ()) = true →
            n = 32 := fun hz => by
          rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> first | rfl | cases hz
        cases pa with
        | vec vr => exact vr.elim
        | imm cv =>
          rcases Option.some.inj hc' with ⟨rfl, rfl⟩
          have hcv : cv = va := trel1_inv hrel; subst hcv
          exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
            (armMovImm_wp d ((-cv).setWidth 64) s)
            (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
            (fun hn32 => by subst hn32; rfl)) h32 (by
              dsimp only [OpCode.wp, lift1, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
              simpa using hwp)
        | gpr r => cases r with | SP => cases hc' | reg rx =>
          rcases Option.some.inj hc' with ⟨rfl, rfl⟩
          have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using (trel1_inv hrel).2
          exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
            (by rw [emitClean_cons, emitClean_nil]; exact armSubNegDir_wp (armWidthOf n) d rx s)
            (by rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
              BitVec.setWidth_setWidth_of_le _ hnw, hrx])
            (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx]))
            h32 (by
              dsimp only [OpCode.wp, lift1, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
              simpa using hwp)
      | _ => cases hc
    · cases t <;> cases hc
    · cases hc
  | «not» t =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    · cases t with
      | bool =>
        have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
        rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨a, ⟨⟩⟩
        cases pa with
        | vec vr => exact vr.elim
        | imm cb =>
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          have hcb : cb = a := trel1_inv hrel; subst hcb
          refine armKeepFin1 rfl d _ rfl (rv := !cb)
            (armWp_mono (armMovImm_wp d (BitVec.ofNat 64 (!cb).toNat) s) ?_)
            (by dsimp only [OpCode.wp, lift1] at hwp; simpa using hwp)
          rintro s' rfl
          exact ⟨by simp [GprHolds, get_wr_same],
            fun _ => abiGprHolds_bool_01' (get_wr_same s d _), rfl,
            frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
        | flag cond =>
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          have hpc : cond.interp s.status = a := trel1_inv hrel
          refine armKeepFin1 rfl d _ rfl (rv := !a) (armWp_mono (by
            rw [emitClean_cons, emitClean_nil]; exact armCset64_wp d (armNegCond cond) s) ?_)
            (by dsimp only [OpCode.wp, lift1] at hwp; simpa using hwp)
          rintro s' rfl
          refine ⟨by simp [GprHolds, get_wr_same, armNegCond_interp, hpc],
            fun _ => abiGprHolds_bool_01' (by simp [get_wr_same, armNegCond_interp, hpc]), rfl,
            frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
        | gpr r => cases r with | SP => cases hc | reg rx =>
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          have hrx : (s.regs.getXReg rx).toBitVec.setWidth 8 = BitVec.ofNat 8 a.toNat := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using trel1_inv hrel
          refine armKeepFin1 rfl d _ rfl (rv := !a) (armWp_mono (by
            rw [emitClean_cons, emitClean_nil]
            exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
              simp only [t_step_simp, ConstExpr.interp!, Reg64s.setRegOrSp, Reg64s.setRegOrSp64,
                RegWidth.bits]
              exact hk _ rfl) ?_) (by dsimp only [OpCode.wp, lift1] at hwp; simpa using hwp)
          rintro s' rfl
          refine ⟨?_, (fun hz => by cases hz), rfl,
            frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
          simp only [GprHolds, get_reg, Reg64s.getXReg_setXReg_same]
          rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), setWidth8_xor,
            BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hrx]
          cases a <;> decide
      | bits n =>
        have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
        rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
        obtain ⟨hn, hc'⟩ := armOpIns_not_bits_inv hc
        have hn64 := mem_armWidths_le_64 hn; have hnw := mem_armWidths_le_armWidth hn
        have h32 : armZeroExtOp (.not (.bits n)) (pa, ()) (.gpr (.reg d), ()) = true →
            n = 32 := fun hz => by
          rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> first | rfl | cases hz
        cases pa with
        | vec vr => exact vr.elim
        | imm cv =>
          rcases Option.some.inj hc' with ⟨rfl, rfl⟩
          have hcv : cv = va := trel1_inv hrel; subst hcv
          exact armKeepFinBits rfl d _ rfl (rv := ~~~cv) (armWrDst_scr_of_eq hn64 d hdS hscr
            (armMovImm_wp d ((~~~cv).setWidth 64) s)
            (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
            (fun hn32 => by subst hn32; rfl)) h32 (by
              dsimp only [OpCode.wp, lift1, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
              simpa using hwp)
        | gpr r => cases r with | SP => cases hc' | reg rx =>
          rcases Option.some.inj hc' with ⟨rfl, rfl⟩
          have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using (trel1_inv hrel).2
          exact armKeepFinBits rfl d _ rfl (rv := ~~~va) (armWrDst_scr_of_eq hn64 d hdS hscr
            (by rw [emitClean_cons, emitClean_nil]; exact armOrnNotDir_wp (armWidthOf n) d rx s)
            (by apply BitVec.eq_of_getLsbD_eq; intro i hi
                rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp [hi, armWidthOf, ← hrx])
            (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx]))
            h32 (by
              dsimp only [OpCode.wp, lift1, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hwp
              simpa using hwp)
      | float _ | pair _ _ => cases hc
    · cases t <;> cases hc
    · cases hc
  | shl t =>
    cases t with
    | bits n =>
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
      · exact armOpScr_keep_shift_fallsTo rfl d rfl (Or.inl rfl) hkeep hc hdsts hscr hrel hwp
      · cases hc
    | _ => cases hkeep
  | lshr t =>
    cases t with
    | bits n =>
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
      · exact armOpScr_keep_shift_fallsTo rfl d rfl (Or.inr (Or.inl rfl))
          hkeep hc hdsts hscr hrel hwp
      · cases hc
    | _ => cases hkeep
  | ashr t =>
    cases t with
    | bits n =>
      rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
      · exact armOpScr_keep_shift_fallsTo rfl d rfl (Or.inr (Or.inr rfl))
          hkeep hc hdsts hscr hrel hwp
      · cases hc
    | _ => cases hkeep
  | _ => cases hkeep

/-! ## 4. Scratch-Aware ALU / Compare / Select Helper `armOpScr_alu_spec` (`OPT-7b`) -/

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
          fun hr => congrArg UInt64.toBitVec (hx16 (hr.elim id fun ⟨h, _⟩ => by cases h))⟩,
          by simpa [tupDstGprs] using hfr⟩)
  · refine armFallsTo_of_wp
      (armWp_mono (armBinOpScr_wp bk pa pb d hci hd hga hgb hscr hpa hpb)
        fun s' ⟨hg, hm, hfr, hs, hx16⟩ =>
          ⟨⟨⟨(armBinEval bk va vb, ()), hres, .cons hg.1 .nil, ?_⟩, hm, hs,
            fun hr => congrArg UInt64.toBitVec (hx16 hr)⟩, ?_⟩)
    · intro hz
      have hn32 : n = 32 := by
        cases code with
        | «and» _ =>
          by_cases h32 : n = 32
          · exact h32
          · exact False.elim (hzAnd ⟨rfl, armZeroExtOp_and_width3 hz h32, hz⟩)
        | lshr _ => exact absurd rfl hbk.2
        | _ => exact beq_iff_eq.mp hz
      subst hn32
      exact ⟨by decide, hg.2 rfl⟩
    · simpa [tupDstGprs] using hfr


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

private theorem armLeaArithScr_disp_wp [Host] {w : Nat} (hw : w = 32 ∨ w = 64)
    (d src : XReg) (dw : BitVec w) {addDisp : Instr}
    (hadd : armAddSubImmI? false (armWidthOf w) d src dw = some addDisp)
    {s₀ s₁ : MachineData} {baseVal : BitVec w}
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hfr1 : armMach.Frame armCondReads s₀ s₁ armScratch [] maskNone)
    (hs1 : (s₁.regs.getXReg src).toBitVec.setWidth w = baseVal) (hdmem1 : s₁.dmem = s₀.dmem)
    {saOut : Option (ScrAddr Reg)}
    (hsa1 : ScrAddrOk armMach armScratch (some (.reg .X16)) saOut s₁) :
    _root_.Program.wp (emitClean [addDisp]) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) w (baseVal + dw) ∧
      armMach.mem s' = armMach.mem s₀ ∧
      armMach.Frame armCondReads s₀ s' (.reg d :: armScratch) [] maskNone ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [.reg d] saOut) s')
      (fun _ _ => False) s₁ := by
  have hw64 : w ≤ 64 := by rcases hw with rfl | rfl <;> decide
  have hwle : w ≤ (armWidthOf w).bits := by rcases hw with rfl | rfl <;> decide
  have hw32 : w = 32 → armWidthOf w = .W32 := fun e => by subst e; rfl
  have hd16 : XRegOrSp.reg .X16 ≠ XRegOrSp.reg d := fun e => by
    cases e; exact (xreg_ne_scratch_of_not_mem hd).1 rfl
  have hwp := armAddSubImmI_wp hw64 hwle hw32 false d src dw hadd s₁
  simp only [emitClean_cons, emitClean_nil]
  refine armWp_mono hwp ?_
  rintro s' ⟨val64, rfl, hval, hvalZ⟩
  simp only [Bool.false_eq_true, ↓reduceIte, hs1] at hval
  have hk16 : armMach.getGpr (wr s₁ d val64) (.reg .X16) = armMach.getGpr s₁ (.reg .X16) :=
    getGpr_wr_ne s₁ d val64 hd16
  have hsa' := scrAddrOk_kill_reg hd hsa1 hk16 fun r _ hnr => getGpr_wr_ne s₁ d val64 hnr
  refine ⟨⟨⟨hw64, by simpa [GprHolds, armMach, get_wr_same] using hval⟩, fun e => ?_⟩,
    hdmem1, armFrame_scratch_wr hfr1 (frame_wr d _ List.mem_cons_self maskNone), hsa'⟩
  subst e
  have hz := hvalZ rfl
  simp only [Bool.false_eq_true, ↓reduceIte, hs1, BitVec.setWidth_eq] at hz
  simpa [armMach, get_wr_same] using hz

private theorem armLeaArithScr_disp2_wp [Host] {w : Nat} (hw : w = 32 ∨ w = 64)
    (d : XReg) (v₁ : BitVec 64) (dw : BitVec w) {addDisp : Instr}
    (hadd : armAddSubImmI? false (armWidthOf w) d d dw = some addDisp)
    {s₀ : MachineData} {baseVal : BitVec w}
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hv1 : v₁.setWidth w = baseVal)
    {sa : Option (ScrAddr Reg)}
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s₀) :
    _root_.Program.wp (emitClean [addDisp]) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) w (baseVal + dw) ∧
      armMach.mem s' = armMach.mem s₀ ∧
      armMach.Frame armCondReads s₀ s' (.reg d :: armScratch) [] maskNone ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [.reg d] sa) s')
      (fun _ _ => False) (wr s₀ d v₁) := by
  have hw64 : w ≤ 64 := by rcases hw with rfl | rfl <;> decide
  have hwle : w ≤ (armWidthOf w).bits := by rcases hw with rfl | rfl <;> decide
  have hw32 : w = 32 → armWidthOf w = .W32 := fun e => by subst e; rfl
  have hd16 : XRegOrSp.reg .X16 ≠ XRegOrSp.reg d := fun e => by
    cases e; exact (xreg_ne_scratch_of_not_mem hd).1 rfl
  have hs1 : ((wr s₀ d v₁).regs.getXReg d).toBitVec.setWidth w = baseVal := by
    rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, hv1]
  have hwp := armAddSubImmI_wp hw64 hwle hw32 false d d dw hadd (wr s₀ d v₁)
  simp only [emitClean_cons, emitClean_nil]
  refine armWp_mono hwp ?_
  rintro s' ⟨val64, rfl, hval, hvalZ⟩
  simp only [Bool.false_eq_true, ↓reduceIte, hs1] at hval
  have hne : ∀ r, r ≠ .reg d → armMach.getGpr (wr (wr s₀ d v₁) d val64) r = armMach.getGpr s₀ r :=
    fun r hnr => by rw [getGpr_wr_ne _ d val64 hnr, getGpr_wr_ne _ d v₁ hnr]
  have hsa' := scrAddrOk_kill_reg hd hsa (hne _ hd16) fun r _ hnr => hne r hnr
  have hfr : armMach.Frame armCondReads s₀ (wr (wr s₀ d v₁) d val64)
      (.reg d :: armScratch) [] maskNone :=
    ⟨fun r hr => hne r fun e => hr (e ▸ List.mem_cons_self),
     fun v _ => v.elim, fun _ _ => rfl⟩
  refine ⟨⟨⟨hw64, by simpa [GprHolds, armMach, get_wr_same] using hval⟩, fun e => ?_⟩,
    rfl, hfr, hsa'⟩
  subst e
  have hz := hvalZ rfl
  simp only [Bool.false_eq_true, ↓reduceIte, hs1, BitVec.setWidth_eq] at hz
  simpa [armMach, get_wr_same] using hz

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
  obtain ⟨⟨ci, cl', sa'⟩, hci, hEq⟩ := Option.map_eq_some_iff.mp hc
  clear hc; have hc := hci; clear hci
  dsimp only at hEq
  obtain ⟨h1, h2, h3⟩ : emitClean ci = c ∧ cl' = clob ∧ sa' = saOut := by
    simpa only [Prod.mk.injEq] using hEq
  subst h1; subst h2; subst h3
  dsimp only [armLeaArithScrIns] at hc
  cases hok : (w == 32 || w == 64)
  · rw [hok] at hc; cases hc
  · rw [hok] at hc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    have hw : w = 32 ∨ w = 64 := by
      cases h32 : (w == 32)
      · rw [h32, Bool.false_or] at hok; exact Or.inr (beq_iff_eq.mp hok)
      · exact Or.inl (beq_iff_eq.mp h32)
    have hw64 : w ≤ 64 := by rcases hw with rfl | rfl <;> decide
    have hww : w = (armWidthOf w).bits := by rcases hw with rfl | rfl <;> rfl
    have hsc_lt : sc.shift < (armWidthOf w).bits := by
      have h1 : sc.shift ≤ 3 := by cases sc <;> decide
      have h2 : 3 < (armWidthOf w).bits := by rcases hw with rfl | rfl <;> decide
      omega
    cases rd with
    | SP => cases hc
    | reg d =>
      cases idx with
      | SP => cases hc
      | reg ri =>
        have hd16 : XRegOrSp.reg .X16 ≠ XRegOrSp.reg d := fun e => by
          cases e; exact (xreg_ne_scratch_of_not_mem hrd).1 rfl
        simp only [bind, Option.bind_some] at hc
        have hri : (s.regs.getXReg ri).toBitVec.setWidth w = vi := by
          simpa [GprHolds, armMach, get_reg] using hvi.2
        have mkSft_wp : ∀ (dst rb : XReg) (hrb : (s.regs.getXReg rb).toBitVec.setWidth w = vb),
            _root_.Program.wp
              [Kraken.Directive.instr (armIselInsI (.ADD_s (zr dst (armWidthOf w))
                (zr rb (armWidthOf w))
                { reg := zr ri (armWidthOf w), amount := Int64.ofNat sc.shift,
                  shift := .LSL }))]
              (fun s' => s' = wr s dst ((vb + (vi <<< sc.shift)).setWidth 64))
              (fun _ _ => False) s := fun dst rb hrb => by
          refine armWp_mono (armAddShiftLslDir_wp (armWidthOf w) dst rb ri sc.shift hsc_lt s) ?_
          rintro s' rfl; rw [← hww, hrb, hri]
        cases base? with
        | some rbase => cases rbase with
          | SP => cases hc
          | reg rb =>
            have hrb : (s.regs.getXReg rb).toBitVec.setWidth w = vb := by
              simpa [GprHolds, armMach, get_reg] using (hvb (.reg rb) rfl).2
            have hrb16 : XRegOrSp.reg rb ≠ XRegOrSp.reg .X16 :=
              fun e => hbase (.reg rb) rfl (e ▸ x16_mem_scratch)
            have hri16 : XRegOrSp.reg ri ≠ XRegOrSp.reg .X16 :=
              fun e => hidx (e ▸ x16_mem_scratch)
            dsimp only at hc
            cases hdisp : (disp.toBitVec.setWidth w == 0#w)
            · rw [hdisp] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
              cases hhit : (w == 64 && sa == some (.idxShift false (.reg rb) (.reg ri) sc))
              · rw [hhit] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
                obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
                rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
                rw [emitClean_cons, emitClean_cons, emitClean_nil]
                refine armWp_cons (mkSft_wp d rb hrb) ?_
                rintro s₁ rfl
                simpa [emitClean_cons, emitClean_nil, Option.isSome_some] using
                  armLeaArithScr_disp2_wp hw d ((vb + (vi <<< sc.shift)).setWidth 64)
                    (disp.toBitVec.setWidth w) hadd hrd
                    (by rw [BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq]) hsa
              · rw [hhit] at hc; simp only [↓reduceIte] at hc
                have ⟨hw64Eq, hsaEq⟩ := Bool.and_eq_true _ _ |>.mp hhit
                have hw64' : w = 64 := beq_iff_eq.mp hw64Eq; subst hw64'
                obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
                rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
                have hrb' : (s.regs.getXReg rb).toBitVec = vb := by
                  simpa [BitVec.setWidth_eq] using hrb
                have hri' : (s.regs.getXReg ri).toBitVec = vi := by
                  simpa [BitVec.setWidth_eq] using hri
                have hsaK := beq_iff_eq.mp hsaEq; subst hsaK
                rcases hsa with ⟨sr, hsr, hmem, hregs, heval⟩; cases hsr
                have h16 : (s.regs.getXReg .X16).toBitVec.setWidth 64 =
                    vb + (vi <<< sc.shift) := by
                  change get s (.reg .X16) =
                    ScrAddr.eval (get s) (.idxShift false (.reg rb) (.reg ri) sc) at heval
                  simpa [ScrAddr.eval, hrb', hri', get_reg,
                    BitVec.setWidth_eq] using heval
                have hfr0 :=
                  Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
                have hsaK' : ScrAddrOk armMach armScratch (some (.reg .X16))
                    (some (.idxShift false (.reg rb) (.reg ri) sc)) s :=
                  ⟨.reg .X16, rfl, hmem, hregs, heval⟩
                simpa [Option.isSome_some] using
                  armLeaArithScr_disp_wp hw d .X16 (disp.toBitVec.setWidth 64) hadd hrd hfr0 h16
                    rfl hsaK'
            · rw [hdisp] at hc; simp only [↓reduceIte] at hc
              have hc0' : disp.toBitVec.setWidth w = 0#w := beq_iff_eq.mp hdisp
              rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
              simp only [emitClean_cons, emitClean_nil]
              refine armWp_mono (mkSft_wp d rb hrb) ?_
              rintro s' hs'; subst hs'
              let v : BitVec 64 := (vb + (vi <<< sc.shift)).setWidth 64
              have hk16 : armMach.getGpr (wr s d v) (.reg .X16) = armMach.getGpr s (.reg .X16) :=
                getGpr_wr_ne s d v hd16
              have hsa' := scrAddrOk_kill_reg hrd hsa hk16 fun r _ hnr => getGpr_wr_ne s d v hnr
              refine ⟨⟨⟨hw64, ?_⟩, fun hw32 => ?_⟩, rfl,
                frame_wr d v List.mem_cons_self maskNone, hsa'⟩
              · simp [get_wr_same, BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq,
                  hc0', Option.isSome_some]
              · subst hw32; simp [get_wr_same, hc0', Option.isSome_some]
        | none =>
          dsimp only at hc
          cases hsh0b : (sc.shift == 0)
          · rw [hsh0b] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
            have haw32 : armWidthOf 32 = .W32 := rfl
            have haw64 : armWidthOf 64 = .W64 := rfl
            have mkUbfm_wp : ∀ (dst : XReg), _root_.Program.wp
                [Kraken.Directive.instr (armIselInsI (.UBFM (zr dst (armWidthOf w))
                  (zr ri (armWidthOf w)) (((armWidthOf w).bits - sc.shift) % (armWidthOf w).bits)
                  ((armWidthOf w).bits - 1 - sc.shift)))]
                (fun s' => s' = wr s dst ((vi <<< sc.shift).setWidth 64))
                (fun _ _ => False) s := fun dst => by
              have hwp := armShiftImmDir_wp .shl (armWidthOf w) dst ri sc.shift hsc_lt s
              cases hw with
              | inl e =>
                subst e; rw [haw32] at hwp ⊢; refine armWp_mono hwp ?_; rintro s' rfl
                simp only [RegWidth.bits, MemWidth.bits] at *; rw [hri]
              | inr e =>
                subst e; rw [haw64] at hwp ⊢; refine armWp_mono hwp ?_; rintro s' rfl
                simp only [RegWidth.bits, MemWidth.bits] at *; rw [hri]
            cases hdisp : (disp.toBitVec.setWidth w == 0#w)
            · rw [hdisp] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
              obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
              rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
              rw [emitClean_cons, emitClean_cons, emitClean_nil]
              refine armWp_cons (mkUbfm_wp d) ?_
              rintro s₁ rfl
              simpa [emitClean_cons, emitClean_nil, Option.isSome_none, BitVec.zero_add] using
                armLeaArithScr_disp2_wp hw d ((vi <<< sc.shift).setWidth 64)
                  (disp.toBitVec.setWidth w) hadd hrd
                  (by rw [BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq]) hsa
            · rw [hdisp] at hc; simp only [↓reduceIte] at hc
              have hc0' : disp.toBitVec.setWidth w = 0#w := beq_iff_eq.mp hdisp
              rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
              simp only [emitClean_cons, emitClean_nil]
              refine armWp_mono (mkUbfm_wp d) ?_
              rintro s' hs'; subst hs'
              let v : BitVec 64 := (vi <<< sc.shift).setWidth 64
              have hk16 : armMach.getGpr (wr s d v) (.reg .X16) = armMach.getGpr s (.reg .X16) :=
                getGpr_wr_ne s d v hd16
              have hsa' := scrAddrOk_kill_reg hrd hsa hk16 fun r _ hnr => getGpr_wr_ne s d v hnr
              refine ⟨⟨⟨hw64, ?_⟩, fun hw32 => ?_⟩, rfl,
                frame_wr d v List.mem_cons_self maskNone, hsa'⟩
              · simp [get_wr_same, BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq,
                  hc0', Option.isSome_none]
              · subst hw32; simp [get_wr_same, hc0', Option.isSome_none]
          · rw [hsh0b] at hc; simp only [↓reduceIte] at hc
            have hsh0 : sc.shift = 0 := beq_iff_eq.mp hsh0b
            have hsh_eval : (0#w + (vi <<< sc.shift)) = vi := by
              simp [hsh0, BitVec.shiftLeft_zero, BitVec.zero_add]
            cases hdisp : (disp.toBitVec.setWidth w == 0#w)
            · rw [hdisp] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
              obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
              rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
              have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
              simpa [hsh_eval] using
                armLeaArithScr_disp_wp hw d ri (disp.toBitVec.setWidth w) hadd hrd hfr0 hri rfl
                  hsa
            · rw [hdisp] at hc; simp only [↓reduceIte] at hc
              have hc0' : disp.toBitVec.setWidth w = 0#w := beq_iff_eq.mp hdisp
              rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
              simp only [emitClean_cons, emitClean_nil]
              have haw32 : armWidthOf 32 = .W32 := rfl
              have haw64 : armWidthOf 64 = .W64 := rfl
              have horr_wp : _root_.Program.wp
                  [ins (.ORR_s (zr d (armWidthOf w)) (xzr (armWidthOf w)) (sh ri))]
                  (fun s' => s' = wr s d (vi.setWidth 64)) (fun _ _ => False) s := by
                cases hw with
                | inl e =>
                  subst e
                  exact armDirFallsTo_wp (fun {_} _ _ _ _ hk => by
                    rw [haw32]
                    simp only [t_step_simp, getRegOrZr_xzr, Int64.toInt_zero,
                      Int.toNat_zero, BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits,
                      BitVec.zero_or]
                    rw [hri]; exact hk _ rfl)
                | inr e =>
                  subst e
                  exact armDirFallsTo_wp (fun {_} _ _ _ _ hk => by
                    rw [haw64]
                    simp only [t_step_simp, getRegOrZr_xzr, Int64.toInt_zero,
                      Int.toNat_zero, BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits,
                      BitVec.zero_or]
                    rw [hri]; simpa [BitVec.setWidth_eq] using hk _ rfl)
              refine armWp_mono horr_wp ?_
              rintro s' hs'; subst hs'
              let v : BitVec 64 := vi.setWidth 64
              have hk16 : armMach.getGpr (wr s d v) (.reg .X16) = armMach.getGpr s (.reg .X16) :=
                getGpr_wr_ne s d v hd16
              have hsa' := scrAddrOk_kill_reg hrd hsa hk16 fun r _ hnr => getGpr_wr_ne s d v hnr
              refine ⟨⟨⟨hw64, ?_⟩, fun hw32 => ?_⟩, rfl,
                frame_wr d v List.mem_cons_self maskNone, hsa'⟩
              · simp [get_wr_same, BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq,
                  hsh_eval, hc0', Option.isSome_none]
              · subst hw32; simp [get_wr_same, hsh_eval, hc0', Option.isSome_none]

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
  obtain ⟨⟨ci, cl', sa'⟩, hci, hEq⟩ := Option.map_eq_some_iff.mp hc
  clear hc; have hc := hci; clear hci
  dsimp only at hEq
  obtain ⟨h1, h2, h3⟩ : emitClean ci = c ∧ cl' = clob ∧ sa' = saOut := by
    simpa only [Prod.mk.injEq] using hEq
  subst h1; subst h2; subst h3
  dsimp only [armLeaArithZextScrIns] at hc
  cases rd with
  | SP => simp at hc
  | reg d =>
    cases idx with
    | SP => simp at hc
    | reg ri =>
      have hd16 : XRegOrSp.reg .X16 ≠ XRegOrSp.reg d := fun e => by
        cases e; exact (xreg_ne_scratch_of_not_mem hrd).1 rfl
      have hri : (s.regs.getXReg ri).toBitVec.setWidth 32 = vi := by
        simpa [GprHolds, armMach, get_reg] using hvi.2
      simp only [bind, Option.bind_some] at hc
      cases base? with
      | none =>
        dsimp only at hc; split at hc
        · simp at hc
        · rename_i hle
          have h32 : shift ≤ 32 := Nat.ble_eq.mp (not_not_eq_true hle)
          by_cases hdisp : disp == 0
          · have hd0 : disp.toBitVec = 0#64 := by have := beq_iff_eq.mp hdisp; subst this; rfl
            simp only [hdisp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl, rfl⟩
            simp only [emitClean_cons, emitClean_nil]
            refine armWp_mono (armUbfmZextShiftDir_wp' d ri shift h32 s) ?_
            rintro s' hs'; subst hs'
            let v : BitVec 64 :=
              ((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<< shift
            have hk16 : armMach.getGpr (wr s d v) (.reg .X16) = armMach.getGpr s (.reg .X16) :=
              getGpr_wr_ne s d v hd16
            have hsa' := scrAddrOk_kill_reg hrd hsa hk16 fun r _ hnr => getGpr_wr_ne s d v hnr
            refine ⟨⟨by decide, ?_⟩, rfl, frame_wr d v List.mem_cons_self maskNone, hsa'⟩
            simp [get_wr_same, hri, hd0]
          · simp only [hdisp, Bool.false_eq_true, ↓reduceIte,
              Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨addDisp, hadd, rfl, rfl, rfl⟩
            rw [emitClean_cons, emitClean_cons, emitClean_nil]
            refine armWp_cons (armUbfmZextShiftDir_wp' d ri shift h32 s) ?_
            rintro s₁ rfl
            have hwp := armLeaArithScr_disp2_wp (.inr rfl) d
              (((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<< shift)
              (disp.toBitVec.setWidth 64) hadd hrd
              (by rw [BitVec.setWidth_eq, hri]) hsa
            refine armWp_mono hwp ?_
            rintro s' ⟨hg, hm, hfr, hsa'⟩
            dsimp only
            exact ⟨by simpa [BitVec.setWidth_eq] using hg.holds, hm, hfr, hsa'⟩
      | some rbase => cases rbase with
        | SP => simp at hc
        | reg rb =>
          have hrb : (s.regs.getXReg rb).toBitVec = vb := by
            simpa [GprHolds, armMach, get_reg] using (hvb (.reg rb) rfl).2
          have hrb16 : XRegOrSp.reg rb ≠ XRegOrSp.reg .X16 :=
            fun e => hbase (.reg rb) rfl (e ▸ x16_mem_scratch)
          have hri16 : XRegOrSp.reg ri ≠ XRegOrSp.reg .X16 :=
            fun e => hidx (e ▸ x16_mem_scratch)
          simp only [Option.bind_eq_some_iff] at hc
          rcases hc with ⟨amt, hamt, hc⟩
          have hamtNat := armExtendAmount?_some' hamt
          by_cases hdisp : disp == 0
          · have hd0 : disp.toBitVec = 0#64 := by have := beq_iff_eq.mp hdisp; subst this; rfl
            simp only [hdisp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl, rfl⟩
            simp only [emitClean_cons, emitClean_nil]
            refine armWp_mono (armAddUxtwDir_wp d rb ri amt s) ?_
            rintro s' hs'; subst hs'
            let v : BitVec 64 := (s.regs.getXReg rb).toBitVec +
              ((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<< armExtendAmountToNat amt
            have hk16 : armMach.getGpr (wr s d v) (.reg .X16) = armMach.getGpr s (.reg .X16) :=
              getGpr_wr_ne s d v hd16
            have hsa' := scrAddrOk_kill_reg hrd hsa hk16 fun r _ hnr => getGpr_wr_ne s d v hnr
            refine ⟨⟨by decide, ?_⟩, rfl, frame_wr d v List.mem_cons_self maskNone, hsa'⟩
            simp [get_wr_same, hrb, hri, hamtNat, hd0]
          · simp only [hdisp, Bool.false_eq_true, ↓reduceIte] at hc
            cases hsc : AddrScale.ofShift? shift with
            | none =>
              rw [hsc] at hc; dsimp only at hc
              obtain ⟨addDisp, hadd, hc⟩ := Option.bind_eq_some_iff.mp hc
              rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
              rw [emitClean_cons, emitClean_cons, emitClean_nil]
              refine armWp_cons (armAddUxtwDir_wp d rb ri amt s) ?_
              rintro s₁ hs₁; subst hs₁
              let v1 : BitVec 64 := (s.regs.getXReg rb).toBitVec +
                ((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<<
                  armExtendAmountToNat amt
              have hwp := armLeaArithScr_disp2_wp (.inr rfl) d v1 (disp.toBitVec.setWidth 64)
                hadd (baseVal := vb + (vi.setWidth 64 <<< shift)) hrd
                (by dsimp only [v1]; rw [BitVec.setWidth_eq, hrb, hri, hamtNat]) hsa
              refine armWp_mono hwp ?_
              rintro s' ⟨hg, hm, hfr, hsa'⟩
              simpa [BitVec.setWidth_eq, Option.isSome_some] using ⟨hg.holds, hm, hfr, hsa'⟩
            | some sc =>
              rw [hsc] at hc; dsimp only at hc
              have hscShift : sc.shift = shift := by
                rcases shift with _ | _ | _ | _ | _ <;> cases hsc <;> rfl
              by_cases hsaEq : sa == some (.idxShift true (.reg rb) (.reg ri) sc)
              · simp only [hsaEq, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq,
                  Prod.mk.injEq] at hc
                rcases hc with ⟨addDisp, hadd, rfl, rfl, rfl⟩
                have hsaK := beq_iff_eq.mp hsaEq; subst hsaK
                rcases hsa with ⟨sr, hsr, hmem, hregs, heval⟩; cases hsr
                have h16 : (s.regs.getXReg .X16).toBitVec.setWidth 64 =
                    vb + (vi.setWidth 64 <<< shift) := by
                  change get s (.reg .X16) =
                    ScrAddr.eval (get s) (.idxShift true (.reg rb) (.reg ri) sc) at heval
                  simpa [ScrAddr.eval, hrb, hri, hscShift, get_reg, BitVec.setWidth_eq]
                    using heval
                have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
                have hsaK' : ScrAddrOk armMach armScratch (some (.reg .X16))
                    (some (.idxShift true (.reg rb) (.reg ri) sc)) s :=
                  ⟨.reg .X16, rfl, hmem, hregs, heval⟩
                have hwp := armLeaArithScr_disp_wp (.inr rfl) d .X16 (disp.toBitVec.setWidth 64)
                  hadd hrd hfr0 h16 rfl hsaK'
                refine armWp_mono hwp ?_
                rintro s' ⟨hg, hm, hfr, hsa'⟩
                simpa [BitVec.setWidth_eq, Option.isSome_some] using ⟨hg.holds, hm, hfr, hsa'⟩
              · have hsaNe : (sa == some (.idxShift true (.reg rb) (.reg ri) sc)) = false :=
                  Bool.eq_false_iff.mpr hsaEq
                simp only [hsaNe, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff,
                  Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨addDisp, hadd, rfl, rfl, rfl⟩
                rw [emitClean_cons, emitClean_cons, emitClean_nil]
                refine armWp_cons (armAddUxtwDir_wp d rb ri amt s) ?_
                rintro s₁ rfl
                let v1 : BitVec 64 := (s.regs.getXReg rb).toBitVec +
                  ((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<<
                    armExtendAmountToNat amt
                have hwp := armLeaArithScr_disp2_wp (.inr rfl) d v1 (disp.toBitVec.setWidth 64)
                  hadd (baseVal := vb + (vi.setWidth 64 <<< shift)) hrd
                  (by dsimp only [v1]; rw [BitVec.setWidth_eq, hrb, hri, hamtNat]) hsa
                refine armWp_mono hwp ?_
                rintro s' ⟨hg, hm, hfr, hsa'⟩
                simpa [BitVec.setWidth_eq, Option.isSome_some] using ⟨hg.holds, hm, hfr, hsa'⟩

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
  dsimp only [armGpr] at hc_in
  unfold armLeaArith armLeaArithIns emitCleanPair at hc_in
  simp only [Option.map_map, Option.map_eq_some_iff] at hc_in
  rcases hc_in with ⟨⟨ci, cl', saOut⟩, hci, rfl, rfl⟩
  have hscr : armLeaArithScr none w base? idx sc disp rd = some (emitClean ci, cl', saOut) :=
    Option.map_eq_some_iff.mpr ⟨_, hci, rfl⟩
  exact (@armLeaArithScr_spec armLeaArithScr h k none w base? idx sc disp rd (emitClean ci) cl'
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
  dsimp only [armGpr] at hc_in
  unfold armLeaArith armLeaArithIns emitCleanPair at hc_in
  simp only [Option.map_map, Option.map_eq_some_iff] at hc_in
  rcases hc_in with ⟨⟨ci, cl', saOut⟩, hci, rfl, rfl⟩
  have hscr : armLeaArithScr none 32 base? idx sc disp rd = some (emitClean ci, cl', saOut) :=
    Option.map_eq_some_iff.mpr ⟨_, hci, rfl⟩
  exact (@armLeaArithScr_spec armLeaArithScr h k none 32 base? idx sc disp rd (emitClean ci) cl'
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
    PureIns 2 ci := by
  dsimp only [armLeaArithScrIns] at h; split at h; · cases h
  cases rd <;> cases idx <;> cases base? <;> try cases ‹Reg›
  all_goals pure_ins h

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
    PureIns 2 ci := by
  dsimp only [armLeaArithZextScrIns] at h
  cases rd <;> cases idx <;> cases base? <;> try cases ‹Reg›
  all_goals pure_ins h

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
