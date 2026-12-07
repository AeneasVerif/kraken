module

public import LeanQbe.T.Arm64.IselLemmas30
public import LeanQbe.T.Arm64.IselLemmas31

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 3

Shared non-flag post-Part-2 proofs unifying scratch and non-scratch specs:
`armMulHi_*`, `armSetcc_zext`, `armTestOp_zext`, `armOp_zext_non32_fallsTo`,
`armOpScr_keep_fallsTo`, `armOpScr_{bin,cmp,sel}_spec`, and `armLeaArith{,Zext}{,Scr}_*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

theorem armMulHi_spec {h : Host} {k : Nat} {isSigned : Bool} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {rd : Reg} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hc_in : armMulHi isSigned n pa pb rd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ armScratch) (hrd : rd ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' =>
        let hi : BitVec n :=
          if isSigned then (BitVec.ofInt (n + n) (va.toInt * vb.toInt)).extractLsb' n n
          else BitVec.ofNat n (va.toNat * vb.toNat / 2 ^ n)
        GprHolds (armMach.getGpr s' rd) (.bits n) hi ∧ armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  dsimp only [armMulHiIns] at hc
  split at hc
  · cases hc
  · rename_i hok
    have hn' : n = 32 ∨ n = 64 := by cases h32 : (n == 32) <;> cases h64 : (n == 64) <;> simp_all
    have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
    cases rd with
    | SP => simp at hc
    | reg dhi =>
      simp only [Option.bind_some, bind, Option.bind_eq_some_iff] at hc
      rcases hc with ⟨⟨ca, ra⟩, ha, hc2⟩
      dsimp only at hc2
      rcases hc2 with ⟨⟨cb, rb⟩, hb, htail⟩
      dsimp only at htail
      have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_left _ hr)
      have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_right _ hr)
      rcases hn' with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        simp only [List.append_assoc]; rw [← List.append_assoc ca cb, emitClean_append]
        refine armFallsTo_of_wp (armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_)
        rintro s₂ ⟨hra, hrb, _, _, hd₂, hst₂, hfr₂⟩
        simp only [emitClean_cons, emitClean_nil]
        have hmul64 : _root_.Program.wp [Kraken.Directive.instr (if isSigned then
              armIselInsI (.SMADDL (zr .X16 .W64) (zr ra .W32) (zr rb .W32) (xzr .W64))
              else armIselInsI (.UMADDL (zr .X16 .W64) (zr ra .W32) (zr rb .W32) (xzr .W64)))]
            (fun s' => s' = wr s₂ .X16 (BitVec.ofInt 64
              (if isSigned then va.signed * vb.signed + (0#64).signed
               else va.unsigned * vb.unsigned + (0#64).signed)))
            (fun _ _ => False) s₂ := by
          cases isSigned
          · exact armDirFallsTo_wp
              (d := ins (.UMADDL (zr .X16 .W64) (zr ra .W32) (zr rb .W32) (xzr .W64)))
              fun {_} p next jmp Q hk => by
                simp only [t_step_simp, hra, hrb, RegWidth.bits, MemWidth.bits]; exact hk _ rfl
          · exact armDirFallsTo_wp
              (d := ins (.SMADDL (zr .X16 .W64) (zr ra .W32) (zr rb .W32) (xzr .W64)))
              fun {_} p next jmp Q hk => by
                simp only [t_step_simp, hra, hrb, RegWidth.bits, MemWidth.bits]; exact hk _ rfl
        refine armWp_cons hmul64 fun s₃ hs₃ => ?_
        refine armWp_mono (armDirFallsTo_wp (Q := fun s' =>
            s' = wr s₃ dhi (((s₃.regs.getXReg .X16).toBitVec >>> 32).setWidth 64))
          fun {_} p next jmp Q hk => by
            simp only [t_step_simp]; rw [evalUBFM_32_63]
            simp only [BitVec.setWidth_eq]; exact hk _ rfl)
          fun s₄ hs₄ => ?_
        subst hs₄ hs₃
        refine ⟨⟨⟨hn64, ?_⟩, hd₂⟩, armFrame_status_eq (fun r hr => ?_) hst₂⟩
        · simp only [get_wr_same, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
          cases isSigned <;> (first | exact umulw32_hi' va vb | exact smulw32_hi' va vb)
        · have hr' : r ≠ .reg dhi ∧ r ≠ .reg .X16 ∧ r ∉ armScratch := by
            have := ne_of_not_mem_armScratch (fun h => hr (List.mem_cons_of_mem _ h))
            exact ⟨fun e => hr (e ▸ List.mem_cons_self), this.1,
              fun hm => hr (List.mem_cons_of_mem _ hm)⟩
          rw [get_wr_of_ne _ dhi _ r hr'.1, get_wr_of_ne s₂ .X16 _ r hr'.2.1]
          exact hfr₂.1 r hr'.2.2
      · simp only [show (64 == 32) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at htail
        rcases htail with ⟨rfl, rfl⟩
        rw [emitClean_append, emitClean_cons, emitClean_nil]
        refine armFallsTo_of_wp (armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_)
        rintro s₂ ⟨hra, hrb, _, _, hd₂, hst₂, hfr₂⟩
        simp only [BitVec.setWidth_eq] at hra hrb
        have hmulH : _root_.Program.wp [Kraken.Directive.instr (if isSigned then
              armIselInsI (.SMULH (zr dhi .W64) (zr ra .W64) (zr rb .W64))
              else armIselInsI (.UMULH (zr dhi .W64) (zr ra .W64) (zr rb .W64)))]
            (fun s' => s' = wr s₂ dhi
              (if isSigned then (BitVec.ofInt 128 (va.signed * vb.signed)).extractLsb' 64 64
               else BitVec.ofNat 64 (va.toNat * vb.toNat / 2 ^ 64)))
            (fun _ _ => False) s₂ := by
          cases isSigned
          · exact armDirFallsTo_wp (d := ins (.UMULH (zr dhi .W64) (zr ra .W64) (zr rb .W64)))
              fun {_} p next jmp Q hk => by
                simp only [t_step_simp, BitVec.setWidth_eq, RegWidth.bits, MemWidth.bits, hra, hrb]
                rw [show (64 + 64 : Nat) = 128 from rfl, umulw64_hi']; exact hk _ rfl
          · exact armDirFallsTo_wp (d := ins (.SMULH (zr dhi .W64) (zr ra .W64) (zr rb .W64)))
              fun {_} p next jmp Q hk => by
                simp only [t_step_simp, RegWidth.bits, MemWidth.bits, hra, hrb]; exact hk _ rfl
        refine armWp_mono hmulH fun s₃ hs₃ => ?_
        subst hs₃
        refine ⟨⟨⟨hn64, ?_⟩, hd₂⟩, armFrame_status_eq (fun r hr => ?_) hst₂⟩
        · cases isSigned <;> simp [get_wr_same, BitVec.signed]
        · have hr' : r ≠ .reg dhi ∧ r ∉ armScratch :=
            ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
          rw [get_wr_of_ne s₂ dhi _ r hr'.1]; exact hfr₂.1 r hr'.2

theorem armMulHi_noLab {isSigned : Bool} {n : Nat} {pa pb : PArg Reg Empty ArmCond (.bits n)}
    {rd : Reg} {c : List Directive} {clob : FlagMask}
    (hc : armMulHi isSigned n pa pb rd = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab hc l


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
    refine ⟨⟨abiGprHolds_bool_01' (get_wr_same s d _), rfl⟩,
      frame_wr d _ List.mem_cons_self FlagMask.none⟩
  | SP =>
    refine armWp_cons (armCset64_wp .X16 c s) ?_
    rintro s₁ rfl
    refine armWp_mono (armMovToSp_wp .X16 (wr s .X16 _)) ?_
    rintro s' rfl
    refine ⟨⟨abiGprHolds_bool_01' (by simp [get_sp, get_wr_same]), rfl⟩,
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


private theorem armWrDst_scr_of_eq [Host] {c : List Directive} {n : Nat} (hn : n ≤ 64)
    (d : XReg) (hdS : XRegOrSp.reg d ∉ armScratch) {scr : List (Reg × BitVec 64)}
    {s : MachineData} {val64 : BitVec 64} {target : BitVec n}
    (hscr : ScrOk armMach armScratch scr s)
    (hwp : _root_.Program.wp c (fun s' => s' = wr s d val64) (fun _ _ => False) s)
    (hval : val64.setWidth n = target)
    (hvalZ : n = 32 → val64 = target.setWidth 64) :
    _root_.Program.wp c (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) target ∧
      (n = 32 → armMach.getGpr s' (.reg d) = target.setWidth 64) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] maskNone ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s :=
  armWp_mono hwp fun s' hs' => by
    subst hs'
    refine ⟨⟨hn, by simpa [get_wr_same] using hval⟩, fun hn32 => by
      simpa [get_wr_same] using hvalZ hn32, rfl, frame_wr d _ List.mem_cons_self maskNone,
      scrOk_wr_nonScr hscr hdS⟩

private theorem armZextOp_scr_wp [Host] {m n : Nat} (pa : PArg Reg Empty ArmCond (.bits m))
    (d : XReg) (hdS : XRegOrSp.reg d ∉ armScratch) {scr : List (Reg × BitVec 64)}
    {va : BitVec m} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armZextOpIns m n pa d = some (c, clob))
    (hp : armMach.PArgHolds s (.bits m) pa va) (hle : m ≤ n)
    (hscr : ScrOk armMach armScratch scr s) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va.setWidth n) ∧
      AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va.setWidth n) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  dsimp only [armZextOpIns] at hc; split at hc
  · simp at hc
  · rename_i hok; replace hok := not_not_eq_true hok
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] at hok
    have hn64 := mem_armWidths_le_64 hok.1.2
    have fin0 : ∀ {val64 : BitVec 64} {p : List Directive},
        _root_.Program.wp p (fun s' => s' = wr s d val64) (fun _ _ => False) s →
        val64 = (va.setWidth n).setWidth 64 →
        _root_.Program.wp p (fun s' =>
          GprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va.setWidth n) ∧
          AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va.setWidth n) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' [.reg d] [] maskNone ∧
          ScrOk armMach armScratch scr s') (fun _ _ => False) s := fun {val64} _ hwp hv =>
      armWp_mono hwp fun s' hs' => by
        subst hs'
        have habi :
            AbiGprHolds (armMach.getGpr (wr s d val64) (.reg d)) (.bits n) (va.setWidth n) :=
          ⟨hn64, by simpa [get_wr_same] using hv⟩
        exact ⟨habi.toGprHolds, habi, rfl, frame_wr d _ List.mem_cons_self maskNone,
          scrOk_wr_nonScr hscr hdS⟩
    cases pa with
    | vec vr => exact vr.elim
    | imm ca =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; simp only [Machine.PArgHolds] at hp; subst hp
      exact fin0 (armMovImm_wp d ((ca.setWidth n).setWidth 64) s) rfl
    | gpr r => cases r with | SP => simp at hc | reg rx =>
      have hrx : (s.regs.getXReg rx).toBitVec.setWidth m = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hp.2
      rcases mem_armWidths hok.1.1 with rfl | rfl | rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        exact fin0 (armUbfmLow64_wp (m := 8) (by decide) (by decide) d rx s)
          (by rw [hrx, ← setWidth64_of_zext hle va])
      · simp only [show (16 == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        exact fin0 (armUbfmLow64_wp (m := 16) (by decide) (by decide) d rx s)
          (by rw [hrx, ← setWidth64_of_zext hle va])
      · simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq,
          Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        exact fin0 (armMovRegDir_wp .W32 d rx s)
          (by simp only [RegWidth.bits, MemWidth.bits]; rw [hrx, ← setWidth64_of_zext hle va])
      · simp only [show (64 == 8) = false from rfl, show (64 == 16) = false from rfl,
          show (64 == 32) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        have hn64' : n = 64 := by rcases mem_armWidths hok.1.2 with rfl | rfl | rfl | rfl <;> omega
        subst hn64'
        exact fin0 (armMovRegDir_wp .W64 d rx s) (by simpa [BitVec.setWidth_eq] using hrx)

private theorem armOfBoolOp_scr_wp [Host] {n : Nat} (pa : PArg Reg Empty ArmCond .bool)
    (d : XReg) (hdS : XRegOrSp.reg d ∉ armScratch) {scr : List (Reg × BitVec 64)}
    {b : Bool} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armOfBoolOpIns n pa d = some (c, clob))
    (hp : armMach.PArgHolds s .bool pa b)
    (hscr : ScrOk armMach armScratch scr s) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) (BitVec.ofNat n b.toNat) ∧
      AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (BitVec.ofNat n b.toNat) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  dsimp only [armOfBoolOpIns] at hc; split at hc
  · simp at hc
  · rename_i hn; replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    have hsw : (BitVec.ofNat n b.toNat).setWidth 64 = BitVec.ofNat 64 b.toNat := by
      cases b <;> rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> rfl
    have fin0 : ∀ {val64 : BitVec 64} {p : List Directive},
        _root_.Program.wp p (fun s' => s' = wr s d val64) (fun _ _ => False) s →
        val64 = BitVec.ofNat 64 b.toNat →
        _root_.Program.wp p (fun s' =>
          GprHolds (armMach.getGpr s' (.reg d)) (.bits n) (BitVec.ofNat n b.toNat) ∧
          AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (BitVec.ofNat n b.toNat) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' [.reg d] [] maskNone ∧
          ScrOk armMach armScratch scr s') (fun _ _ => False) s := fun {val64} _ hwp hv =>
      armWp_mono hwp fun s' hs' => by
        subst hs'
        have hwr : armMach.getGpr (wr s d val64) (.reg d) = val64 := get_wr_same s d val64
        have habi : AbiGprHolds (armMach.getGpr (wr s d val64) (.reg d)) (.bits n)
            (BitVec.ofNat n b.toNat) :=
          ⟨hn64, by rw [hwr, hv, ← hsw]⟩
        exact ⟨habi.toGprHolds, habi, rfl, frame_wr d _ List.mem_cons_self maskNone,
          scrOk_wr_nonScr hscr hdS⟩
    cases pa with
    | vec vr => exact vr.elim
    | gpr r => cases r with | SP => simp at hc | reg rx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
      have hrx : (s.regs.getXReg rx).toBitVec.setWidth 8 = BitVec.ofNat 8 b.toNat := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hp
      refine fin0 (armUbfmLow64_wp (m := 8) (by decide) (by decide) d rx s) ?_
      rw [hrx]; cases b <;> rfl
    | imm cb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; simp only [Machine.PArgHolds] at hp; subst hp
      exact fin0 (armMovImm_wp d (BitVec.ofNat 64 cb.toNat) s) rfl
    | flag cond =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
      have hpc : cond.interp s.status = b := hp
      exact fin0 (armCset64_wp d cond s) (by rw [hpc])

private theorem armSextOp_scr_wp [Host] {m n : Nat} (pa : PArg Reg Empty ArmCond (.bits m))
    (d : XReg) (hdS : XRegOrSp.reg d ∉ armScratch) {scr : List (Reg × BitVec 64)}
    {va : BitVec m} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armSextOpIns m n pa d = some (c, clob))
    (hp : armMach.PArgHolds s (.bits m) pa va) (hle : m ≤ n)
    (hscr : ScrOk armMach armScratch scr s) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va.signExtend n) ∧
      (n = 32 → armMach.getGpr s' (.reg d) = (va.signExtend n).setWidth 64) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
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
      rcases hc with ⟨rfl, rfl⟩; simp only [Machine.PArgHolds] at hp; subst hp
      exact armWrDst_scr_of_eq hn64 d hdS hscr
        (armMovImm_wp d ((ca.signExtend n).setWidth 64) s)
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
        (fun hn32 => by subst hn32; rfl)
    | gpr r => cases r with | SP => simp at hc | reg rx =>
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
        exact armWrDst_scr_of_eq hn64 d hdS hscr
          (armSbfmLow_wp (armWidthOf n) (m := 8) (by decide) (by omega) d rx s)
          (by rw [BitVec.setWidth_setWidth_of_le _ hn64, hrx, hse_trunc])
          (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])
      · simp only [show (16 == 8) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        exact armWrDst_scr_of_eq hn64 d hdS hscr
          (armSbfmLow_wp (armWidthOf n) (m := 16) (by decide) (by omega) d rx s)
          (by rw [BitVec.setWidth_setWidth_of_le _ hn64, hrx, hse_trunc])
          (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])
      · simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.some.injEq,
          Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        exact armWrDst_scr_of_eq hn64 d hdS hscr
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
        exact armWrDst_scr_of_eq hn64 d hdS hscr (armMovRegDir_wp .W64 d rx s)
          (by simpa [BitVec.setWidth_eq] using hrx) (fun h => by cases h)

private theorem armTruncOp_scr_wp [Host] {m n : Nat} (pa : PArg Reg Empty ArmCond (.bits m))
    (d : XReg) (hdS : XRegOrSp.reg d ∉ armScratch) {scr : List (Reg × BitVec 64)}
    {va : BitVec m} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armTruncOpIns m n pa d = some (c, clob))
    (hp : armMach.PArgHolds s (.bits m) pa va) (hle : n ≤ m)
    (hscr : ScrOk armMach armScratch scr s) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va.setWidth n) ∧
      ((n = 32 ∨ armHasNoGprArg (sig := [.bits m]) (pa, ()) = true) →
        armMach.getGpr s' (.reg d) = (va.setWidth n).setWidth 64) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] clob ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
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
      rcases hc with ⟨rfl, rfl⟩; simp only [Machine.PArgHolds] at hp; subst hp
      refine armWp_mono (armMovImm_wp d ((ca.setWidth n).setWidth 64) s) ?_
      rintro s' rfl
      refine ⟨⟨hn64, by dsimp only [armMach]; rw [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]⟩,
        fun _ => get_wr_same s d _, rfl, frame_wr d _ List.mem_cons_self maskNone,
        scrOk_wr_nonScr hscr hdS⟩
    | gpr r => cases r with | SP => simp at hc | reg rx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
      have hrx : (s.regs.getXReg rx).toBitVec.setWidth m = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hp.2
      refine armWp_mono (armWrDst_scr_of_eq hn64 d hdS hscr (armMovRegDir_wp (armWidthOf n) d rx s)
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw,
          ← BitVec.setWidth_setWidth_of_le (s.regs.getXReg rx).toBitVec hle, hrx])
        (fun hn32 => by
          subst hn32
          rw [show (armWidthOf 32).bits = 32 from rfl,
            ← BitVec.setWidth_setWidth_of_le (s.regs.getXReg rx).toBitVec hle, hrx])) ?_
      rintro s' ⟨hg, h32, hm, hfr, hsc⟩
      exact ⟨hg, fun h => h32 (h.elim id fun hf => by cases hf), hm, hfr, hsc⟩

/-! ## 2. `armBoolNoGpr_abi_wp` and `armOp_zext_non32_fallsTo` (`OPT-10a`) -/

private theorem armBoolNoGpr_abi_wp [Host] {sig : List Ty} (code : OpCode sig [.bool])
    (pas : Tup (PArg Reg Empty ArmCond) sig) (d : XReg) {c : List Instr} {clob : FlagMask}
    {vs : Tup Val sig} {P : Tup Val [.bool] → Prop} {s : MachineData}
    (hnog : armHasNoGprArg pas = true) (hc : armBoolOpIns code pas d = some (c, clob))
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  have hBoolImm : ∀ (res : Bool), P (res, ()) →
      _root_.Program.wp (emitClean (armMovImmI d (BitVec.ofNat 64 res.toNat))) (fun s' =>
        (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
        (fun _ _ => False) s := fun res hP =>
    armWp_mono (armMovImm_wp d (BitVec.ofNat 64 res.toNat) s) fun s' hs' => by
      subst hs'; exact ⟨⟨res, hP, abiGprHolds_bool_01' (get_wr_same s d _)⟩, rfl,
        frame_wr d _ List.mem_cons_self maskNone⟩
  have hBoolFlag : ∀ {res : Bool} (cond : ArmCond), cond.interp s.status = res → P (res, ()) →
      _root_.Program.wp (emitClean [armCset64I d cond]) (fun s' =>
        (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
        (fun _ _ => False) s := fun {res} cond hcond hP => by
    simp only [emitClean_cons, emitClean_nil]
    refine armWp_mono (armCset64_wp d cond s) fun s' hs' => by
      subst hs'; exact ⟨⟨res, hP, abiGprHolds_bool_01' (by simp [get_wr_same, hcond])⟩, rfl,
        frame_wr d _ List.mem_cons_self maskNone⟩
  have argInAbi : ∀ {tmp : XReg} {pa : PArg Reg Empty ArmCond .bool} {v : Bool}
      {ca : List Instr} {ra : XReg} {sx : MachineData},
      armBoolArgInIns tmp pa = some (ca, ra) → armMach.PArgHolds sx .bool pa v →
      pa.gprs = [] →
      _root_.Program.wp (emitClean ca) (fun s' =>
        (s'.regs.getXReg ra).toBitVec = BitVec.ofNat 64 v.toNat ∧
        s'.dmem = sx.dmem ∧ s'.status = sx.status ∧
        armMach.Frame armCondReads sx s' [.reg tmp] [] maskNone) (fun _ _ => False) sx := by
    intro tmp pa v ca ra sx ha hp hnp
    cases pa with
    | vec vr => exact vr.elim
    | gpr _ => simp [PArg.gprs] at hnp
    | imm b =>
      simp only [armBoolArgInIns, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩; simp only [Machine.PArgHolds] at hp; subst hp
      refine armWp_mono (armMovImm_wp tmp (BitVec.ofNat 64 b.toNat) sx) ?_
      rintro s' rfl
      exact ⟨by simp, rfl, rfl, frame_wr tmp _ List.mem_cons_self maskNone⟩
    | flag c =>
      simp only [armBoolArgInIns, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩; simp only [Machine.PArgHolds] at hp
      simp only [emitClean_cons, emitClean_nil]
      refine armWp_mono (armCset64_wp tmp c sx) ?_
      rintro s' rfl
      exact ⟨by simp [hp], rfl, rfl, frame_wr tmp _ List.mem_cons_self maskNone⟩
  have fallback2 : ∀ (op : Nat) (pa pb : PArg Reg Empty ArmCond .bool) {va vb : Bool}
      {ca cb : List Instr} {ra rb : XReg},
      armBoolArgInIns .X16 pa = some (ca, ra) → armBoolArgInIns .X17 pb = some (cb, rb) →
      pa.gprs = [] → pb.gprs = [] →
      armMach.PArgHolds s .bool pa va → armMach.PArgHolds s .bool pb vb →
      (res : Bool) → P (res, ()) →
      res = (match op with | 0 => va && vb | 1 => va || vb | _ => va != vb) →
      _root_.Program.wp (emitClean (ca ++ cb ++ [match op with
        | 0 => armIselInsI (.AND_s (zr d .W32) (zr ra .W32) (sh rb))
        | 1 => armIselInsI (.ORR_s (zr d .W32) (zr ra .W32) (sh rb))
        | _ => armIselInsI (.EOR_s (zr d .W32) (zr ra .W32) (sh rb))])) (fun s' =>
        (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
        (fun _ _ => False) s := by
    intro op pa pb va vb ca cb ra rb ha hb hna hnb hpa hpb res hP hres
    rw [emitClean_append, emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
    refine armWp_append (argInAbi ha hpa hna) ?_
    rintro s₁ ⟨hra₁, hd₁, hst₁, hfr₁⟩
    have hpb₁ : armMach.PArgHolds s₁ .bool pb vb := by
      cases pb with
      | vec v => exact v.elim
      | gpr _ => simp [PArg.gprs] at hnb
      | imm _ => exact hpb
      | flag _ => simpa [Machine.PArgHolds, armMach, Machine.evalCond, hst₁] using hpb
    refine armWp_append (argInAbi hb hpb₁ hnb) ?_
    rintro s₂ ⟨hrb₂, hd₂, hst₂, hfr₂⟩
    have hra₂ : (s₂.regs.getXReg ra).toBitVec = BitVec.ofNat 64 va.toNat := by
      have h16 : ra = .X16 := by
        cases pa with
        | vec v => exact v.elim
        | gpr _ => simp at hna
        | imm _ => simp [armBoolArgInIns] at ha; exact ha.2.symm
        | flag _ => simp [armBoolArgInIns] at ha; exact ha.2.symm
      subst h16
      have hx := hfr₂.1 (.reg .X16) (fun h => by simp at h)
      simpa [get_reg, hra₁] using hx
    have hfrS := armFrame_scratch2 hfr₁ hfr₂
    have h32a : (s₂.regs.getXReg ra).toBitVec.setWidth 32 = BitVec.ofNat 32 va.toNat := by
      rw [hra₂]; cases va <;> rfl
    have h32b : (s₂.regs.getXReg rb).toBitVec.setWidth 32 = BitVec.ofNat 32 vb.toNat := by
      rw [hrb₂]; cases vb <;> rfl
    cases op with
    | zero =>
      rw [show (match (0 : Nat) with
        | 0 => armIselInsI (.AND_s (zr d .W32) (zr ra .W32) (sh rb))
        | 1 => armIselInsI (.ORR_s (zr d .W32) (zr ra .W32) (sh rb))
        | _ => armIselInsI (.EOR_s (zr d .W32) (zr ra .W32) (sh rb))) =
        armIselInsI (.AND_s (zr d .W32) (zr ra .W32) (sh rb)) from rfl]
      refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
        simp only [t_step_simp, Reg64s.setRegOrZr, Reg64s.setRegOrZr64,
          Reg64s.getRegOrZr, Reg64s.getRegOrZr64, zr, Int64.toInt_zero, Int.toNat_zero,
          BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits]
        exact hk _ rfl) ?_
      rintro s' rfl
      refine ⟨⟨res, hP, abiGprHolds_bool_01' ?_⟩, hd₂.trans hd₁,
        armFrame_scratch_wr hfrS (frame_wr d _ List.mem_cons_self maskNone)⟩
      dsimp only
      simp only [get_reg, Reg64s.getXReg_setXReg_same, hres]
      change BitVec.zeroExtend 64 ((s₂.regs.getXReg ra).toBitVec.setWidth 32 &&&
        (s₂.regs.getXReg rb).toBitVec.setWidth 32) = _
      rw [h32a, h32b]; cases va <;> cases vb <;> rfl
    | succ op => cases op with
      | zero =>
        rw [show (match (1 : Nat) with
          | 0 => armIselInsI (.AND_s (zr d .W32) (zr ra .W32) (sh rb))
          | 1 => armIselInsI (.ORR_s (zr d .W32) (zr ra .W32) (sh rb))
          | _ => armIselInsI (.EOR_s (zr d .W32) (zr ra .W32) (sh rb))) =
          armIselInsI (.ORR_s (zr d .W32) (zr ra .W32) (sh rb)) from rfl]
        refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
          simp only [t_step_simp, Reg64s.setRegOrZr, Reg64s.setRegOrZr64,
            Reg64s.getRegOrZr, Reg64s.getRegOrZr64, zr, Int64.toInt_zero, Int.toNat_zero,
            BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits]
          exact hk _ rfl) ?_
        rintro s' rfl
        refine ⟨⟨res, hP, abiGprHolds_bool_01' ?_⟩, hd₂.trans hd₁,
          armFrame_scratch_wr hfrS (frame_wr d _ List.mem_cons_self maskNone)⟩
        dsimp only
        simp only [get_reg, Reg64s.getXReg_setXReg_same, hres]
        change BitVec.zeroExtend 64 ((s₂.regs.getXReg ra).toBitVec.setWidth 32 |||
          (s₂.regs.getXReg rb).toBitVec.setWidth 32) = _
        rw [h32a, h32b]; cases va <;> cases vb <;> rfl
      | succ op =>
        rw [show (match op.succ.succ with
          | 0 => armIselInsI (.AND_s (zr d .W32) (zr ra .W32) (sh rb))
          | 1 => armIselInsI (.ORR_s (zr d .W32) (zr ra .W32) (sh rb))
          | _ => armIselInsI (.EOR_s (zr d .W32) (zr ra .W32) (sh rb))) =
          armIselInsI (.EOR_s (zr d .W32) (zr ra .W32) (sh rb)) from rfl]
        refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
          simp only [t_step_simp, Reg64s.setRegOrZr, Reg64s.setRegOrZr64,
            Reg64s.getRegOrZr, Reg64s.getRegOrZr64, zr, Int64.toInt_zero, Int.toNat_zero,
            BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits]
          exact hk _ rfl) ?_
        rintro s' rfl
        refine ⟨⟨res, hP, abiGprHolds_bool_01' ?_⟩, hd₂.trans hd₁,
          armFrame_scratch_wr hfrS (frame_wr d _ List.mem_cons_self maskNone)⟩
        dsimp only
        simp only [get_reg, Reg64s.getXReg_setXReg_same, hres]
        change BitVec.zeroExtend 64 ((s₂.regs.getXReg ra).toBitVec.setWidth 32 ^^^
          (s₂.regs.getXReg rb).toBitVec.setWidth 32) = _
        rw [h32a, h32b]; cases va <;> cases vb <;> rfl
  have hAndOr : ∀ (isOr : Bool) (pa pb : PArg Reg Empty ArmCond .bool) {a b : Bool},
      pa.gprs = [] → pb.gprs = [] →
      armBoolAndOrIns isOr pa pb d = some (c, clob) →
      armMach.PArgHolds s .bool pa a → armMach.PArgHolds s .bool pb b →
      P (if isOr then (a || b, ()) else (a && b, ())) →
      _root_.Program.wp (emitClean c) (fun s' =>
        (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
    intro isOr pa pb a b hna hnb hco hpa hpb hP
    cases pa with
    | vec vr => exact vr.elim | gpr _ => simp at hna
    | flag c1 => cases pb with
      | vec vr => exact vr.elim | gpr _ => simp at hnb
      | imm cb =>
        dsimp only [armBoolAndOrIns] at hco; simp only [Machine.PArgHolds] at hpb; subst hpb
        by_cases heq : cb == isOr
        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
          rcases hco with ⟨rfl, rfl⟩
          exact hBoolImm isOr (by cases isOr <;> cases cb <;>
            first | exact absurd heq (by decide) | simpa using hP)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
          rcases hco with ⟨rfl, rfl⟩
          exact hBoolFlag c1 hpa (by cases isOr <;> cases cb <;>
            first | exact absurd (by decide) heq | simpa using hP)
      | flag c2 =>
        dsimp only [armBoolAndOrIns] at hco; rcases Option.some.inj hco with ⟨rfl, rfl⟩
        by_cases h12 : c1 == c2
        · simp only [h12, ↓reduceIte]; have heq : c1 = c2 := beq_iff_eq.mp h12; subst heq
          have hv : a = b := hpa.symm.trans hpb; subst hv
          exact hBoolFlag c1 hpa (by cases isOr <;> cases a <;> simpa using hP)
        · simp only [h12, Bool.false_eq_true, ↓reduceIte]
          by_cases hneg : c1 == armNegCond c2
          · simp only [hneg, ↓reduceIte]
            have heq : c1 = armNegCond c2 := beq_iff_eq.mp hneg; subst heq
            dsimp only [Machine.PArgHolds, Machine.evalCond, armMach] at hpa hpb
            have hv : a = !b := by rw [← hpa, ← hpb, armNegCond_interp]
            subst hv; exact hBoolImm isOr (by cases isOr <;> cases b <;> simpa using hP)
          · simp only [hneg, Bool.false_eq_true, ↓reduceIte, emitClean_cons]
            refine armWp_cons (armCset64_wp .X16 c1 s) ?_; rintro s₁ rfl
            dsimp only [Machine.PArgHolds, Machine.evalCond, armMach] at hpa hpb
            have h16 : ((wr s .X16 (BitVec.ofNat 64 (c1.interp s.status).toNat)).regs.getXReg
                .X16).toBitVec.setWidth 32 = BitVec.ofNat 32 a.toNat := by
              have hw : (wr s .X16 (BitVec.ofNat 64 (c1.interp s.status).toNat)).regs.getXReg
                  .X16 = UInt64.ofBitVec (BitVec.ofNat 64 (c1.interp s.status).toNat) := by
                simp
              rw [hw]; simp only [hpa]; cases a <;> rfl
            cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
            · cases hb : b
              · have hc2 : c2.toKraken.interp s.status = false := by rw [← hb]; exact hpb
                refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
                  simp only [t_step_simp, RegWidth.bits, MemWidth.bits, hc2]; exact hk _ rfl) ?_
                rintro s' rfl
                refine ⟨⟨a && false, hb ▸ hP, abiGprHolds_bool_01' ?_⟩, rfl,
                  armFrame_scratch_wr (frame_wr .X16 _ x16_mem_scratch maskNone)
                    (frame_wr d _ List.mem_cons_self maskNone)⟩
                simp only [get_reg, Reg64s.getXReg_setXReg_same, hpa]; cases a <;> rfl
              · have hc2 : c2.toKraken.interp s.status = true := by rw [← hb]; exact hpb
                refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
                  simp only [t_step_simp, RegWidth.bits, MemWidth.bits, hc2]; exact hk _ rfl) ?_
                rintro s' rfl
                refine ⟨⟨a && true, hb ▸ hP, abiGprHolds_bool_01' ?_⟩, rfl,
                  armFrame_scratch_wr (frame_wr .X16 _ x16_mem_scratch maskNone)
                    (frame_wr d _ List.mem_cons_self maskNone)⟩
                simp only [get_reg, Reg64s.getXReg_setXReg_same, hpa]; cases a <;> rfl
            · cases hb : b
              · have hc2 : (armNegCond c2).toKraken.interp s.status = true := by
                  have hcb : c2.interp s.status = false := by rw [← hb]; exact hpb
                  change (armNegCond c2).interp s.status = true
                  rw [armNegCond_interp, hcb]; rfl
                refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
                  simp only [t_step_simp, RegWidth.bits, MemWidth.bits, hc2]; exact hk _ rfl) ?_
                rintro s' rfl
                refine ⟨⟨a || false, hb ▸ hP, abiGprHolds_bool_01' ?_⟩, rfl,
                  armFrame_scratch_wr (frame_wr .X16 _ x16_mem_scratch maskNone)
                    (frame_wr d _ List.mem_cons_self maskNone)⟩
                simp only [get_reg, Reg64s.getXReg_setXReg_same, hpa]; cases a <;> rfl
              · have hc2 : (armNegCond c2).toKraken.interp s.status = false := by
                  have hcb : c2.interp s.status = true := by rw [← hb]; exact hpb
                  change (armNegCond c2).interp s.status = false
                  rw [armNegCond_interp, hcb]; rfl
                refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
                  simp only [t_step_simp, RegWidth.bits, MemWidth.bits, hc2]; exact hk _ rfl) ?_
                rintro s' rfl
                refine ⟨⟨a || true, hb ▸ hP, abiGprHolds_bool_01' ?_⟩, rfl,
                  armFrame_scratch_wr (frame_wr .X16 _ x16_mem_scratch maskNone)
                    (frame_wr d _ List.mem_cons_self maskNone)⟩
                simp only [get_reg, Reg64s.getXReg_setXReg_same, hpa]; cases a <;> rfl
    | imm ca => cases pb with
      | vec vr => exact vr.elim | gpr _ => simp at hnb
      | flag c2 =>
        dsimp only [armBoolAndOrIns] at hco; simp only [Machine.PArgHolds] at hpa; subst hpa
        by_cases heq : ca == isOr
        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
          rcases hco with ⟨rfl, rfl⟩
          exact hBoolImm isOr (by cases isOr <;> cases ca <;>
            first | exact absurd heq (by decide) | simpa using hP)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hco
          rcases hco with ⟨rfl, rfl⟩
          exact hBoolFlag c2 hpb (by cases isOr <;> cases ca <;>
            first | exact absurd (by decide) heq | simpa using hP)
      | imm cb =>
        dsimp only [armBoolAndOrIns] at hco
        simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hco
        rcases hco with ⟨⟨ca', ra⟩, ha, ⟨cb', rb⟩, hb, rfl, rfl⟩
        cases isOr
        · exact fallback2 0 (.imm ca) (.imm cb) ha hb rfl rfl hpa hpb _ hP rfl
        · exact fallback2 1 (.imm ca) (.imm cb) ha hb rfl rfl hpa hpb _ hP rfl
  cases code with
  | copy _ =>
    rcases pas with ⟨pa, _⟩; rcases vs with ⟨b, _⟩
    have hpa := trel1_inv hrel; dsimp only [OpCode.wp] at hwp; dsimp only [armBoolOpIns] at hc
    cases pa with
    | vec vr => exact vr.elim | gpr _ => simp [armHasNoGprArg] at hnog
    | imm cb =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩; simp only [Machine.PArgHolds] at hpa; subst hpa
      exact hBoolImm cb hwp
    | flag cond => rcases Option.some.inj hc with ⟨rfl, rfl⟩; exact hBoolFlag cond hpa hwp
  | not _ =>
    rcases pas with ⟨pa, _⟩; rcases vs with ⟨a, _⟩
    have hpa := trel1_inv hrel; dsimp only [OpCode.wp, lift1] at hwp
    dsimp only [armBoolOpIns] at hc
    cases pa with
    | vec vr => exact vr.elim | gpr _ => simp [armHasNoGprArg] at hnog
    | imm cb =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩; simp only [Machine.PArgHolds] at hpa; subst hpa
      exact hBoolImm (!cb) hwp
    | flag cond =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩
      have hpc : cond.interp s.status = a := hpa
      exact hBoolFlag (armNegCond cond) (by rw [armNegCond_interp, hpc]) hwp
  | and _ =>
    rcases pas with ⟨pa, pb, _⟩; rcases vs with ⟨a, b, _⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; dsimp only [OpCode.wp, lift2] at hwp
    dsimp only [armBoolOpIns] at hc
    have hna : pa.gprs = [] := by
      cases pa with | vec v => exact v.elim | gpr _ => simp [armHasNoGprArg] at hnog | _ => rfl
    have hnb : pb.gprs = [] := by
      cases pa with
      | vec v => exact v.elim
      | gpr _ => simp [armHasNoGprArg] at hnog
      | _ => cases pb with
        | vec v => exact v.elim | gpr _ => simp [armHasNoGprArg] at hnog | _ => rfl
    exact hAndOr false pa pb hna hnb hc hpa hpb hwp
  | or _ =>
    rcases pas with ⟨pa, pb, _⟩; rcases vs with ⟨a, b, _⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; dsimp only [OpCode.wp, lift2] at hwp
    dsimp only [armBoolOpIns] at hc
    have hna : pa.gprs = [] := by
      cases pa with | vec v => exact v.elim | gpr _ => simp [armHasNoGprArg] at hnog | _ => rfl
    have hnb : pb.gprs = [] := by
      cases pa with
      | vec v => exact v.elim
      | gpr _ => simp [armHasNoGprArg] at hnog
      | _ => cases pb with
        | vec v => exact v.elim | gpr _ => simp [armHasNoGprArg] at hnog | _ => rfl
    exact hAndOr true pa pb hna hnb hc hpa hpb hwp
  | xor _ =>
    rcases pas with ⟨pa, pb, _⟩; rcases vs with ⟨a, b, _⟩
    have ⟨hpa, hpb⟩ := trel2_inv hrel; dsimp only [OpCode.wp, lift2] at hwp
    dsimp only [armBoolOpIns] at hc
    have hna : pa.gprs = [] := by
      cases pa with | vec v => exact v.elim | gpr _ => simp [armHasNoGprArg] at hnog | _ => rfl
    have hnb : pb.gprs = [] := by
      cases pa with
      | vec v => exact v.elim
      | gpr _ => simp [armHasNoGprArg] at hnog
      | _ => cases pb with
        | vec v => exact v.elim | gpr _ => simp [armHasNoGprArg] at hnog | _ => rfl
    cases pa with
    | vec vr => exact vr.elim | gpr _ => simp at hna
    | flag c1 => cases pb with
      | vec vr => exact vr.elim | gpr _ => simp at hnb
      | imm cb =>
        dsimp only [armBoolXorIns] at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
        simp only [Machine.PArgHolds] at hpb; subst hpb
        have hpc : c1.interp s.status = a := hpa
        cases cb
        · exact hBoolFlag c1 hpc (by simpa using hwp)
        · exact @hBoolFlag (!a) (armNegCond c1) (by rw [armNegCond_interp, hpc])
            (by simpa using hwp)
      | flag c2 =>
        dsimp only [armBoolXorIns] at hc
        simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, rfl, rfl⟩
        exact fallback2 2 (.flag c1) (.flag c2) ha hb rfl rfl hpa hpb _ hwp rfl
    | imm ca => cases pb with
      | vec vr => exact vr.elim | gpr _ => simp at hnb
      | flag c2 =>
        dsimp only [armBoolXorIns] at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
        simp only [Machine.PArgHolds] at hpa; subst hpa
        have hpc : c2.interp s.status = b := hpb
        cases ca
        · exact hBoolFlag c2 hpc (by simpa using hwp)
        · exact @hBoolFlag (!b) (armNegCond c2) (by rw [armNegCond_interp, hpc])
            (by simpa using hwp)
      | imm cb =>
        dsimp only [armBoolXorIns] at hc
        simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨⟨ca', ra⟩, ha, ⟨cb', rb⟩, hb, rfl, rfl⟩
        exact fallback2 2 (.imm ca) (.imm cb) ha hb rfl rfl hpa hpb _ hwp rfl
  | _ => delta armBoolOpIns at hc; cases hc

theorem armBinOpScr_and816_abi_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn' : n = 8 ∨ n = 16) (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {ci : List Instr} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (hz : armZeroExtOp (.and (.bits n))
      ((pa, pb, ()) : Tup (PArg Reg Empty ArmCond) [.bits n, .bits n])
      ((.gpr (.reg d), ()) : Tup (PDst Reg Empty ArmCond) [.bits n]) = true)
    (hc : armBinOpScrIns scr .and n pa pb d = some (ci, clob, scrOut))
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va &&& vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      ScrOk armMach armScratch scrOut s' ∧
      ((∃ rx, pa = .gpr (.reg rx)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16) ∧
      clob = maskNone) (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
  have hw32 : armWidthOf n = .W32 := by rcases hn' with rfl | rfl <;> rfl
  have hmem : (![8, 16, 32, 64].contains n) = false := by rcases hn' with rfl | rfl <;> rfl
  have hne32 : (n == 32) = false := by rcases hn' with rfl | rfl <;> rfl
  have h816 : (n == 8 || n == 16) = true := by rcases hn' with rfl | rfl <;> rfl
  have runRegImm : ∀ (rx : XReg) (imm vr : BitVec n),
      (s.regs.getXReg rx).toBitVec.setWidth n = vr →
      va &&& vb = vr &&& imm →
      (imm == 0#n || (imm != ~~~0#n && armIsValidLogicalImm .W32 (imm.setWidth 64))) = true →
      (if imm == 0#n then some (armMovImmI d 0#64, maskNone, scr)
       else if imm == ~~~0#n then
         some ([armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh rx))], maskNone, scr)
       else if armIsValidLogicalImm .W32 (imm.setWidth 64) then do
         let dir ← armLogicImmDirI .and .W32 d rx (Int64.ofBitVec (imm.setWidth 64))
         some ([dir], maskNone, scr)
       else none) = some (ci, clob, scrOut) →
      _root_.Program.wp (emitClean ci) (fun s' =>
        AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va &&& vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
        ScrOk armMach armScratch scrOut s' ∧
        ((∃ rx', pa = .gpr (.reg rx')) → s'.regs.getXReg .X16 = s.regs.getXReg .X16) ∧
        clob = maskNone) (fun _ _ => False) s := by
    intro rx imm vr hrx hcomm hok hci
    by_cases h0 : (imm == 0#n) = true
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci
      rcases hci with ⟨rfl, rfl, rfl⟩
      have hi0 : imm = 0#n := beq_iff_eq.mp h0
      refine armWp_mono (armMovImm_wp d 0#64 s) ?_; rintro s' rfl
      refine ⟨⟨hn64, ?_⟩, rfl, frame_wr d _ List.mem_cons_self maskNone,
        scrOk_wr_nonScr hscr hd,
        fun _ => Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hd).1, rfl⟩
      dsimp only [armMach]; rw [get_wr_same, hcomm, hi0, BitVec.and_zero]; rcases hn' with rfl | rfl <;> decide
    · simp only [h0, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
      have hm1F : (imm == ~~~0#n) = false := beq_false_of_ne hok.1
      simp only [h0, hm1F, hok.2, Bool.false_eq_true, ↓reduceIte, armLogicImmDirI] at hci
      rcases Option.some.inj hci with ⟨rfl, rfl, rfl⟩
      rw [emitClean_cons, emitClean_nil]
      refine armWp_mono (armLogicImm_wp .and .W32 d rx (imm.setWidth 64) _ rfl s) ?_
      rintro s' rfl
      refine ⟨⟨hn64, ?_⟩, rfl, frame_wr d _ List.mem_cons_self maskNone,
        scrOk_wr_nonScr hscr hd,
        fun _ => Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hd).1, rfl⟩
      dsimp only [armMach]; rw [get_wr_same, hcomm]; dsimp only [armBinEval, RegWidth.bits, MemWidth.bits]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
      by_cases hin : i < n
      · have hi32 : i < 32 := Nat.lt_of_lt_of_le hin hnw32
        have hbit := congrArg (fun z => z.getLsbD i) hrx
        simp only [BitVec.getLsbD_setWidth, hin, decide_true, Bool.true_and] at hbit
        simp [hin, hi32, hbit]
      · have h0' : imm.getLsbD i = false := by
          rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
        by_cases hi32 : i < 32
        · simp [hi32, h0']
        · simp [hi32, h0']
  dsimp only [armZeroExtOp] at hz
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne32, h816, Bool.false_or,
    Bool.true_and] at hz
  dsimp only [armBinOpScrIns] at hc
  simp only [hmem, Bool.false_eq_true, ↓reduceIte, hw32] at hc
  cases pa with
  | vec vr => exact vr.elim
  | gpr r1 => cases r1 with
    | SP => simp at hz
    | reg rx => cases pb with
      | vec vr => exact vr.elim
      | gpr _ => simp at hz
      | imm cb =>
        have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
        have hcb : cb = vb := hpb
        refine runRegImm rx cb va hrx (by rw [hcb]) hz ?_
        by_cases h0 : (cb == 0#n) = true
        · simp only [h0, ↓reduceIte] at hc ⊢; exact hc
        · simp only [h0, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hz
          have hm1F : (cb == ~~~0#n) = false := beq_false_of_ne hz.1
          simp only [h0, hm1F, hz.2, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hc
  | imm ca => cases pb with
    | vec vr => exact vr.elim
    | imm _ => simp at hz
    | gpr r2 => cases r2 with
      | SP => simp at hz
      | reg ry =>
        have hry : (s.regs.getXReg ry).toBitVec.setWidth n = vb := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
        have hca : ca = va := hpa
        refine runRegImm ry ca vb hry (by rw [hca, BitVec.and_comm]) hz ?_
        by_cases h0 : (ca == 0#n) = true
        · simp only [h0, ↓reduceIte] at hc ⊢; exact hc
        · simp only [h0, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hz
          have hm1F : (ca == ~~~0#n) = false := beq_false_of_ne hz.1
          simp only [h0, hm1F, hz.2, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hc

private theorem armLshr816_abi_wp [Host] {n : Nat} (hn' : n = 8 ∨ n = 16)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {ci : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armShiftOpIns .lshr n pa pb d = some (ci, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va >>> (vb.toNat % n)) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
  have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
  have hmem : (![8, 16, 32, 64].contains n) = false := by rcases hn' with rfl | rfl <;> rfl
  have hn3264F : (n == 32 || n == 64) = false := by rcases hn' with rfl | rfl <;> rfl
  have varFb : ∀ {ca ra cb rb},
      armArgInIns .X16 pa = some (ca, ra) → armArgInIns .X17 pb = some (cb, rb) →
      ci = ca ++ cb ++ [armExt32I false n .X16 ra] ++
        [armIselInsI (.AND_i (.low (.reg .X17) .W32) (zr rb .W32) (armShiftMaskConst n))] ++
        [armIselInsI (.LSRV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))] →
      clob = maskNone →
      _root_.Program.wp (emitClean ci) (fun s' =>
        AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va >>> (vb.toNat % n)) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
    intro ca ra cb rb ha hb hceq hclob; subst hceq; subst hclob
    simp only [List.append_assoc, emitClean_append, emitClean_cons, emitClean_nil]
    rw [← List.append_assoc (emitClean ca) (emitClean cb), ← emitClean_append]
    refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
    rintro s₂ ⟨hra, hrb, _, hneB, hd₂, hst₂, hfr₂⟩
    refine armWp_cons (armExt32_wp false hn0 hnw32 .X16 ra s₂ va hra) ?_
    rintro s₃ hs₃
    have hrb3 : (s₃.regs.getXReg rb).toBitVec.setWidth n = vb := by
      rw [hs₃, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneB.symm]; exact hrb
    have hfr₃ : armMach.Frame armCondReads s s₃ armScratch [] maskNone :=
      armFrame_scratch_trans hfr₂ (hs₃ ▸ frame_wr .X16 _ x16_mem_scratch maskNone)
    refine armWp_cons (armDirFallsTo_wp (Q := fun s' =>
        s' = wr s₃ .X17
          (((s₃.regs.getXReg rb).toBitVec.setWidth 32 &&&
            BitVec.ofNat 32 (n - 1)).setWidth 64))
      fun {_} p next jmp Q hk => by
        rcases hn' with rfl | rfl <;>
          (simp only [armShiftMaskConst, t_step_simp, RegWidth.bits, MemWidth.bits];
           exact hk _ (by simp [wr]))) ?_
    rintro s₄ hs₄
    have hfr₄ : armMach.Frame armCondReads s s₄ armScratch [] maskNone :=
      armFrame_scratch_trans hfr₃ (hs₄ ▸ frame_wr .X17 _ x17_mem_scratch maskNone)
    have h16 : (s₄.regs.getXReg .X16).toBitVec.setWidth 32 = va.setWidth 32 := by
      rw [hs₄, Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide : XReg.X17 ≠ .X16), hs₃]
      simp [Reg64s.getXReg_setXReg_same, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
        BitVec.setWidth_eq]
    have h17 : ((s₄.regs.getXReg .X17).toBitVec.setWidth 32).toNat % 32 = vb.toNat % n := by
      rw [hs₄]
      simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      have hrbn : ((s₃.regs.getXReg rb).toBitVec.setWidth 32).toNat % 2 ^ n = vb.toNat := by
        have := congrArg BitVec.toNat hrb3
        simp only [BitVec.toNat_setWidth] at this ⊢
        rcases hn' with rfl | rfl <;> omega
      rcases hn' with rfl | rfl
      · have h7 : (8 - 1) % 2 ^ 32 = 2 ^ 3 - 1 := by decide
        rw [h7, Nat.and_two_pow_sub_one_eq_mod]
        have hlt8 : ((s₃.regs.getXReg rb).toBitVec.setWidth 32).toNat % 2 ^ 3 < 32 := by omega
        rw [Nat.mod_eq_of_lt hlt8]; omega
      · have h15 : (16 - 1) % 2 ^ 32 = 2 ^ 4 - 1 := by decide
        rw [h15, Nat.and_two_pow_sub_one_eq_mod]
        have hlt16 : ((s₃.regs.getXReg rb).toBitVec.setWidth 32).toNat % 2 ^ 4 < 32 := by omega
        rw [Nat.mod_eq_of_lt hlt16]; omega
    refine armWp_mono (armDirFallsTo_wp (Q := fun s' =>
        s' = wr s₄ d ((va.setWidth 32 >>> (vb.toNat % n)).setWidth 64))
      fun {_} p next jmp Q hk => by
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits, h16, h17]
        exact hk _ rfl) ?_
    rintro s' rfl
    refine ⟨⟨hn64, ?_⟩, by rw [hs₄, hs₃]; exact hd₂,
      armFrame_status_eq (fun r hr => ?_) (by rw [hs₄, hs₃]; exact hst₂)⟩
    · rw [get_wr_same]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
      by_cases hi32 : i < 32
      · by_cases hadd : vb.toNat % n + i < n
        · simp [show vb.toNat % n + i < 32 by omega]
        · have h0 : va.getLsbD (vb.toNat % n + i) = false := by
            rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
          simp [h0]
      · have h0 : va.getLsbD (vb.toNat % n + i) = false := by
          rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
        simp [h0]
    · have hne : r ≠ .reg d ∧ r ∉ armScratch :=
        ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
      exact (get_wr_of_ne s₄ d _ r hne.1).trans (hfr₄.1 r hne.2)
  dsimp only [armShiftOpIns] at hc
  simp only [hmem, hn3264F, Bool.false_eq_true, ↓reduceIte] at hc
  cases pa with
  | vec vr => exact vr.elim
  | imm _ =>
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, rfl, rfl⟩
    exact varFb ha hb rfl rfl
  | gpr r1 => cases r1 with
    | SP => simp [armArgInIns, armArgInScr] at hc
    | reg ra => cases pb with
      | vec vr => exact vr.elim
      | gpr _ =>
        simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨⟨ca, ra'⟩, ha, ⟨cb, rb'⟩, hb, rfl, rfl⟩
        exact varFb ha hb rfl rfl
      | imm cb =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        rw [emitClean_cons, emitClean_nil]
        have hcb : cb = vb := hpb
        have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
        have hra32 : ((s.regs.getXReg ra).toBitVec.setWidth 32).setWidth n = va := by
          rwa [BitVec.setWidth_setWidth_of_le _ hnw32]
        have hamt : cb.toNat % n < n := Nat.mod_lt _ hn0
        refine armWp_mono (armDirFallsTo_wp (Q := fun s' =>
            s' = wr s d ((va >>> (cb.toNat % n)).setWidth 64))
          fun {_} p next jmp Q hk => by
            simp only [t_step_simp]
            rw [ubfm_lshr_subword hn' _ hra32 hamt, ← setWidth64_of_zext hnw32]
            exact hk _ rfl) ?_
        rintro s' rfl
        exact ⟨⟨hn64, by dsimp only [armMach]; rw [get_wr_same, hcb]⟩, rfl,
          frame_wr d _ List.mem_cons_self maskNone⟩

theorem armOp_zext_non32_fallsTo {h : Host} {k : Nat} {sig : List Ty} {t0 : Ty}
    {code : OpCode sig [t0]} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {rd : Reg} {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    {vs : Tup Val sig} {P : Tup Val [t0] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hne32 : t0 ≠ .bits 32)
    (hz : armZeroExtOp code pas (.gpr rd, ()) = true)
    (hc_in : armOp code pas (.gpr rd, ()) vh = some (c, clob))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ armScratch) (hrd : rd ∉ armScratch)
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => (∃ rv : Val t0, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' rd) t0 rv) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  cases rd with
  | SP =>
    rcases t0 with _ | w | _ | _ <;> cases code with
    | cmp o t m h => cases t <;> (dsimp only [armZeroExtOp] at hz; cases hz)
    | _ => dsimp only [armZeroExtOp] at hz; cases hz
  | reg d =>
    obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
    have hd1 : ∀ r ∈ @tupDstGprs Reg Empty ArmCond [.bool] (.gpr (.reg d), ()),
        r ∉ armScratch := by
      simpa [tupDstGprs] using hrd
    cases code with
    | zext m n =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      dsimp only [armOpIns] at hc
      exact armFallsTo_of_wp
        (armWp_mono (armZextOp_scr_wp pa d hrd hc (trel1_inv hrel) hwp.1 (scrOk_nil s))
          fun _ ⟨_, ha, hm, hfr, _⟩ => ⟨⟨⟨va.setWidth n, hwp.2, ha⟩, hm⟩,
            hfr.weaken (fun _ h => by simp_all [tupDstGprs]) (fun v => v.elim)
              (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])⟩)
    | ofBool n =>
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨b, ⟨⟩⟩
      dsimp only [armOpIns] at hc
      exact armFallsTo_of_wp
        (armWp_mono (armOfBoolOp_scr_wp pa d hrd hc (trel1_inv hrel) (scrOk_nil s))
          fun _ ⟨_, ha, hm, hfr, _⟩ => ⟨⟨⟨BitVec.ofNat n b.toNat, hwp, ha⟩, hm⟩,
            hfr.weaken (fun _ h => by simp_all [tupDstGprs]) (fun v => v.elim)
              (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])⟩)
    | cmp o t m hm =>
      subst hm; cases t <;> try (dsimp only [armZeroExtOp] at hz; cases hz)
      rename_i w
      rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
      dsimp only [armOpIns] at hc
      have hcScr : ∃ scrOut, armCmpOpScrIns [] o w pa pb (.gpr (.reg d)) =
          some (ci, clob, scrOut) := by
        have hmap := armCmpOpScrIns_nil_fst o w pa pb (.gpr (.reg d))
        rw [hc] at hmap
        cases h0 : armCmpOpScrIns [] o w pa pb (.gpr (.reg d))
        · simp [h0] at hmap
        · rename_i t'; rcases t' with ⟨c', cl', scrOut⟩
          simp only [h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
          exact ⟨scrOut, by simp [hmap.1, hmap.2]⟩
      obtain ⟨scrOut, hscr⟩ := hcScr
      have ⟨hpa, hpb⟩ := trel2_inv hrel
      have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
        hargs r (by cases pa <;> simp [PArg.gprs, tupArgGprs] at hr ⊢; exact Or.inl hr)
      have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
        hargs r (by cases pa <;> cases pb <;> simp [PArg.gprs, tupArgGprs] at hr ⊢ <;>
          first | exact hr | exact Or.inl hr | exact Or.inr hr)
      exact armFallsTo_of_wp (armWp_mono
        (armCmpOpScr_wp o pa pb (.gpr (.reg d)) hscr hga hgb hd1 (scrOk_nil s) hpa hpb)
        fun _ ⟨_, habi, _, hm, hfr, _⟩ =>
          ⟨⟨⟨o.evalBits va vb, hwp, habi (.reg d) rfl⟩, hm⟩, hfr⟩)
    | not _ | xor _ =>
      cases t0 with
      | bool =>
        dsimp only [armZeroExtOp] at hz; dsimp only [armOpIns] at hc
        exact armFallsTo_of_wp (armWp_mono (armBoolNoGpr_abi_wp _ pas d hz hc hrel hwp)
          fun _ ⟨hp, hm, hfr⟩ => ⟨⟨hp, hm⟩, hfr⟩)
      | bits w =>
        have hne : (w == 32) = false := beq_false_of_ne fun e => hne32 (e ▸ rfl)
        dsimp only [armZeroExtOp] at hz; simp only [hne] at hz; cases hz
      | float _ | pair _ _ => dsimp only [armZeroExtOp] at hz; cases hz
    | copy _ =>
      cases t0 with
      | bool =>
        dsimp only [armZeroExtOp] at hz; dsimp only [armOpIns] at hc
        exact armFallsTo_of_wp (armWp_mono (armBoolNoGpr_abi_wp _ pas d hz hc hrel hwp)
          fun _ ⟨hp, hm, hfr⟩ => ⟨⟨hp, hm⟩, hfr⟩)
      | bits w =>
        have hne : (w == 32) = false := beq_false_of_ne fun e => hne32 (e ▸ rfl)
        rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
        dsimp only [armZeroExtOp] at hz
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_or,
          Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
        rcases hz with ⟨hw816, hnog⟩
        have hw64 : w ≤ 64 := by rcases hw816 with rfl | rfl <;> decide
        cases pa with
        | vec v => exact v.elim
        | gpr _ => simp [armHasNoGprArg] at hnog
        | imm cv =>
          have hcv : cv = va := trel1_inv hrel; subst hcv
          dsimp only [armOpIns, armCopyBitsIns] at hc
          have hmem : [8, 16, 32, 64].contains w = true := by rcases hw816 with rfl | rfl <;> rfl
          simp only [hmem, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          refine armFallsTo_of_wp (armWp_mono (armMovImm_wp d (cv.setWidth 64) s) ?_)
          rintro s' rfl
          exact ⟨⟨⟨cv, hwp, ⟨hw64, get_wr_same s d _⟩⟩, rfl⟩,
            frame_wr d _ List.mem_cons_self maskNone⟩
      | float _ | pair _ _ => dsimp only [armZeroExtOp] at hz; cases hz
    | «and» _ =>
      cases t0 with
      | bool =>
        dsimp only [armZeroExtOp] at hz; dsimp only [armOpIns] at hc
        by_cases hnog : armHasNoGprArg pas = true
        · exact armFallsTo_of_wp (armWp_mono (armBoolNoGpr_abi_wp _ pas d hnog hc hrel hwp)
            fun _ ⟨hp, hm, hfr⟩ => ⟨⟨hp, hm⟩, hfr⟩)
        · rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨a, b, ⟨⟩⟩
          have ⟨hpa, hpb⟩ := trel2_inv hrel
          have hsc : pa = .imm false ∨ pb = .imm false := by
            cases hnog' : armHasNoGprArg (sig := [.bool, .bool]) (pa, pb, ())
            · simp only [hnog', Bool.false_or] at hz
              cases pa with
              | vec v => exact v.elim
              | imm ca => cases ca <;> cases pb with
                | vec v => exact v.elim
                | imm cb => cases cb <;> simp at hz ⊢
                | gpr _ | flag _ => simp at hz ⊢
              | gpr _ | flag _ => cases pb with
                | vec v => exact v.elim
                | imm cb => cases cb <;> simp at hz ⊢
                | gpr _ | flag _ => simp at hz
            · exact absurd hnog' hnog
          have hresF : (a && b) = false := by
            rcases hsc with rfl | rfl
            · have ha : false = a := hpa; rw [← ha]; rfl
            · have hb : false = b := hpb; rw [← hb, Bool.and_false]
          have hcMov : armMovImmI d 0#64 = ci ∧ maskNone = clob := by
            dsimp only [armBoolOpIns, armBoolAndOrIns] at hc
            rcases hsc with rfl | rfl
            · cases pb with
              | vec v => exact v.elim
              | imm _ | flag _ => simp [armHasNoGprArg] at hnog
              | gpr r => cases r with
                | SP => simp [armBoolArgInIns] at hc
                | reg _ => simpa using hc
            · cases pa with
              | vec v => exact v.elim
              | imm _ | flag _ => simp [armHasNoGprArg] at hnog
              | gpr r => cases r with
                | SP => simp [armBoolArgInIns] at hc
                | reg _ => simpa using hc
          rcases hcMov with ⟨rfl, rfl⟩
          refine armFallsTo_of_wp (armWp_mono (armMovImm_wp d 0#64 s) ?_)
          rintro s' rfl
          exact ⟨⟨⟨false, by simpa [OpCode.wp, lift2, hresF] using hwp,
            abiGprHolds_bool_01' (get_wr_same s d 0#64)⟩, rfl⟩,
            frame_wr d _ List.mem_cons_self maskNone⟩
      | bits w =>
        have hne : (w == 32) = false := beq_false_of_ne fun e => hne32 (e ▸ rfl)
        rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
        have hw816 : w = 8 ∨ w = 16 := by
          dsimp only [armZeroExtOp] at hz
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_or,
            Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
          exact hz.1
        dsimp only [armOpIns, armBinOpFlagsIns] at hc
        rcases Option.map_eq_some_iff.mp hc with ⟨⟨ci', cl', scrOut⟩, hci', hceq⟩
        rcases Prod.mk.inj hceq with ⟨rfl, rfl⟩
        have hci'' : armBinOpScrIns [] .and w pa pb d = some (ci', cl', scrOut) := by
          dsimp only [armBinOpFlagsScrIns] at hci'
          have hnot3264 : (!(w == 32 || w == 64)) = true := by rcases hw816 with rfl | rfl <;> rfl
          simpa [hnot3264] using hci'
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        exact armFallsTo_of_wp (armWp_mono
          (armBinOpScr_and816_abi_wp hw816 pa pb d hz hci'' hrd (scrOk_nil s) hpa hpb)
          fun _ ⟨habi, hm, hfr, _⟩ => ⟨⟨⟨va &&& vb, by simpa [OpCode.wp, lift2] using hwp, habi⟩,
            hm⟩, hfr⟩)
      | float _ | pair _ _ => dsimp only [armZeroExtOp] at hz; cases hz
    | «or» _ =>
      cases t0 with
      | bool =>
        dsimp only [armZeroExtOp] at hz; dsimp only [armOpIns] at hc
        by_cases hnog : armHasNoGprArg pas = true
        · exact armFallsTo_of_wp (armWp_mono (armBoolNoGpr_abi_wp _ pas d hnog hc hrel hwp)
            fun _ ⟨hp, hm, hfr⟩ => ⟨⟨hp, hm⟩, hfr⟩)
        · rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨a, b, ⟨⟩⟩
          have ⟨hpa, hpb⟩ := trel2_inv hrel
          have hsc : pa = .imm true ∨ pb = .imm true := by
            cases hnog' : armHasNoGprArg (sig := [.bool, .bool]) (pa, pb, ())
            · simp only [hnog', Bool.false_or] at hz
              cases pa with
              | vec v => exact v.elim
              | imm ca => cases ca <;> cases pb with
                | vec v => exact v.elim
                | imm cb => cases cb <;> simp at hz ⊢
                | gpr _ | flag _ => simp at hz ⊢
              | gpr _ | flag _ => cases pb with
                | vec v => exact v.elim
                | imm cb => cases cb <;> simp at hz ⊢
                | gpr _ | flag _ => simp at hz
            · exact absurd hnog' hnog
          have hresT : (a || b) = true := by
            rcases hsc with rfl | rfl
            · have ha : true = a := hpa; rw [← ha]; rfl
            · have hb : true = b := hpb; rw [← hb, Bool.or_true]
          have hcMov : armMovImmI d 1#64 = ci ∧ maskNone = clob := by
            dsimp only [armBoolOpIns, armBoolAndOrIns] at hc
            rcases hsc with rfl | rfl
            · cases pb with
              | vec v => exact v.elim
              | imm _ | flag _ => simp [armHasNoGprArg] at hnog
              | gpr r => cases r with
                | SP => simp [armBoolArgInIns] at hc
                | reg _ => simpa using hc
            · cases pa with
              | vec v => exact v.elim
              | imm _ | flag _ => simp [armHasNoGprArg] at hnog
              | gpr r => cases r with
                | SP => simp [armBoolArgInIns] at hc
                | reg _ => simpa using hc
          rcases hcMov with ⟨rfl, rfl⟩
          refine armFallsTo_of_wp (armWp_mono (armMovImm_wp d 1#64 s) ?_)
          rintro s' rfl
          exact ⟨⟨⟨true, by simpa [OpCode.wp, lift2, hresT] using hwp,
            abiGprHolds_bool_01' (get_wr_same s d 1#64)⟩, rfl⟩,
            frame_wr d _ List.mem_cons_self maskNone⟩
      | bits w =>
        have hne : (w == 32) = false := beq_false_of_ne fun e => hne32 (e ▸ rfl)
        dsimp only [armZeroExtOp] at hz; simp only [hne] at hz; cases hz
      | float _ | pair _ _ => dsimp only [armZeroExtOp] at hz; cases hz
    | trunc m w =>
      have hne : (w == 32) = false := beq_false_of_ne fun e => hne32 (e ▸ rfl)
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      dsimp only [armZeroExtOp] at hz
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_or,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with ⟨hw816, hnog⟩
      have hw64 : w ≤ 64 := by rcases hw816 with rfl | rfl <;> decide
      dsimp only [armOpIns] at hc
      exact armFallsTo_of_wp (armWp_mono
        (armTruncOp_scr_wp pa d hrd hc (trel1_inv hrel) hwp.1 (scrOk_nil s))
        fun _ ⟨_, habi, hm, hfr, _⟩ =>
          ⟨⟨⟨va.setWidth w, hwp.2, ⟨hw64, habi (Or.inr hnog)⟩⟩, hm⟩,
            hfr.weaken (fun _ h => by simp_all [tupDstGprs]) (fun v => v.elim)
              (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])⟩)
    | lshr _ =>
      cases t0 with
      | bits w =>
        have hw816 : w = 8 ∨ w = 16 := by
          have hne : (w == 32) = false := beq_false_of_ne fun e => hne32 (e ▸ rfl)
          dsimp only [armZeroExtOp] at hz
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem,
            decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simp at hne
        rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
        dsimp only [armOpIns] at hc
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
          hargs r (by cases pa <;> simp [PArg.gprs, tupArgGprs] at hr ⊢; exact Or.inl hr)
        have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
          hargs r (by cases pa <;> cases pb <;> simp [PArg.gprs, tupArgGprs] at hr ⊢ <;>
            first | exact hr | exact Or.inl hr | exact Or.inr hr)
        exact armFallsTo_of_wp (armWp_mono (armLshr816_abi_wp hw816 pa pb d hc hga hgb hpa hpb)
          fun _ ⟨habi, hm, hfr⟩ =>
            ⟨⟨⟨va >>> (vb.toNat % w), by simpa [OpCode.wp, lift2] using hwp, habi⟩, hm⟩, hfr⟩)
      | _ => dsimp only [armZeroExtOp] at hz; cases hz
    | add _ | sub _ | mul _ | neg _ | shl _ | ashr _ | rotl _ | rotr _ | bswap _
    | select _ | bitcast _ _ _ =>
      cases t0 with
      | bits w =>
        have hne : (w == 32) = false := beq_false_of_ne fun e => hne32 (e ▸ rfl)
        dsimp only [armZeroExtOp] at hz; simp only [hne] at hz; cases hz
      | _ => dsimp only [armZeroExtOp] at hz; cases hz
    | _ =>
      first
      | (dsimp only [armOpIns] at hc; cases hc)
      | (dsimp only [armZeroExtOp] at hz
         first
         | cases hz
         | exact absurd (beq_iff_eq.mp hz ▸ rfl) hne32)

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

theorem armOpScr_keep_fallsTo {h : Host} {k : Nat} {scr : List (Reg × BitVec 64)}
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
  dsimp only [armKeepScr] at hkeep
  cases code
  all_goals try (dsimp only at hkeep; cases hkeep)
  case copy.refl t =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try (dsimp only [armOpIns] at hc; cases hc)
    all_goals have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
    · rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨b, ⟨⟩⟩
      dsimp only [armOpIns, armBoolOpIns] at hc
      cases pa with
      | vec vr => exact vr.elim
      | gpr r => cases r with | SP => simp at hc | reg rx =>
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
    · rename_i n
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      dsimp only [armOpIns] at hc; split at hc
      rotate_left
      · cases hc
      · rename_i hn; simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
        have hn64 := mem_armWidths_le_64 hn; have hnw := mem_armWidths_le_armWidth hn
        cases pa with
        | vec vr => exact vr.elim
        | imm cv =>
          simp only [armCopyBitsIns, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; have hcv : cv = va := trel1_inv hrel; subst hcv
          refine armKeepFin1 rfl d _ rfl (armWp_mono (armMovImm_wp d (cv.setWidth 64) s) ?_) hwp
          rintro s' rfl
          exact ⟨⟨hn64, by dsimp only [armMach]; rw [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]⟩,
            fun _ => ⟨hn64, get_wr_same s d _⟩, rfl, frame_wr d _ List.mem_cons_self maskNone,
            scrOk_wr_nonScr hscr hdS⟩
        | gpr r => cases r with | SP => simp [armCopyBitsIns] at hc | reg rx =>
          simp only [armCopyBitsIns, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using (trel1_inv hrel).2
          have h32 : armZeroExtOp (.copy (.bits n)) (.gpr (.reg rx), ()) (.gpr (.reg d), ()) = true →
              n = 32 := fun hz => by
            rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> first | rfl | cases hz
          exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
            (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp (armWidthOf n) d rx s)
            (by
              rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw, hrx])
            (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])) h32 hwp
  case bitcast.refl t u htu =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try cases u
    all_goals try (dsimp only [armOpIns] at hc; cases hc)
    rename_i m n; have hmn : m = n := htu; subst hmn
    have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    dsimp only [armOpIns] at hc; split at hc
    rotate_left
    · cases hc
    rename_i hok; simp only [Bool.and_self, List.contains_eq_mem, decide_eq_true_eq] at hok
    have hn64 := mem_armWidths_le_64 hok; have hnw := mem_armWidths_le_armWidth hok
    have hwp' : P (va, ()) := by simpa [OpCode.wp, toBits, ofBits] using hwp
    have h32 : armZeroExtOp (.bitcast (.bits m) (.bits m) htu) (pa, ())
        (.gpr (.reg d), ()) = true → m = 32 := fun hz => by
      rcases mem_armWidths hok with rfl | rfl | rfl | rfl <;> first | rfl | cases hz
    cases pa with
    | vec vr => exact vr.elim
    | imm cv =>
      simp only [armCopyBitsIns, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; have hcv : cv = va := trel1_inv hrel; subst hcv
      exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
        (armMovImm_wp d (cv.setWidth 64) s)
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
        (fun hn32 => by subst hn32; rfl)) h32 hwp'
    | gpr r => cases r with | SP => simp [armCopyBitsIns] at hc | reg rx =>
      simp only [armCopyBitsIns, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      have hrx : (s.regs.getXReg rx).toBitVec.setWidth m = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using (trel1_inv hrel).2
      exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
        (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp (armWidthOf m) d rx s)
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw, hrx])
        (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])) h32 hwp'
  case zext.refl m n =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try (dsimp only [armOpIns] at hc; cases hc)
    have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    dsimp only [armOpIns] at hc
    exact armKeepFin1 rfl d _ rfl
      (armWp_mono (armZextOp_scr_wp pa d hdS hc (trel1_inv hrel) hwp.1 hscr)
        fun _ ⟨hg, habi, hm, hfr, hsc⟩ => ⟨hg, fun _ => habi, hm, hfr, hsc⟩) hwp.2
  case ofBool.refl n =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try (dsimp only [armOpIns] at hc; cases hc)
    have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨b, ⟨⟩⟩
    dsimp only [armOpIns] at hc
    exact armKeepFin1 rfl d _ rfl
      (armWp_mono (armOfBoolOp_scr_wp pa d hdS hc (trel1_inv hrel) hscr)
        fun _ ⟨hg, habi, hm, hfr, hsc⟩ => ⟨hg, fun _ => habi, hm, hfr, hsc⟩) hwp
  case sext.refl m n =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try (dsimp only [armOpIns] at hc; cases hc)
    have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    dsimp only [armOpIns] at hc
    have hn : n ∈ [8, 16, 32, 64] := by
      dsimp only [armSextOpIns] at hc; split at hc
      · simp at hc
      · rename_i hok; replace hok := not_not_eq_true hok
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hok; exact hok.1.2
    exact armKeepFinBits rfl d _ rfl (armSextOp_scr_wp pa d hdS hc (trel1_inv hrel) hwp.1 hscr)
      (fun hz => by rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> first | rfl | cases hz)
      hwp.2
  case trunc.refl m n =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try (dsimp only [armOpIns] at hc; cases hc)
    have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    dsimp only [armOpIns] at hc
    have hn : n ∈ [8, 16, 32, 64] := by
      dsimp only [armTruncOpIns] at hc; split at hc
      · simp at hc
      · rename_i hok; replace hok := not_not_eq_true hok
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hok; exact hok.1.2
    have hn64 := mem_armWidths_le_64 hn
    exact armKeepFin1 rfl d _ rfl
      (armWp_mono (armTruncOp_scr_wp pa d hdS hc (trel1_inv hrel) hwp.1 hscr)
        fun _ ⟨hg, habi, hm, hfr, hsc⟩ =>
          ⟨hg, fun hz => ⟨hn64, habi (by
            dsimp only [armZeroExtOp] at hz
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
              Bool.and_eq_true, beq_iff_eq] at hz
            exact hz.elim Or.inl fun ⟨_, hnog⟩ => Or.inr hnog)⟩, hm, hfr, hsc⟩)
      hwp.2
  case neg.refl t =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try (dsimp only [armOpIns] at hc; cases hc)
    rename_i n
    have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
    rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
    dsimp only [armOpIns] at hc; split at hc
    · simp at hc
    rename_i hn; replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn; have hnw := mem_armWidths_le_armWidth hn
    have h32 : armZeroExtOp (.neg (.bits n)) (pa, ()) (.gpr (.reg d), ()) = true →
        n = 32 := fun hz => by
      rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> first | rfl | cases hz
    cases pa with
    | vec vr => exact vr.elim
    | imm cv =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; have hcv : cv = va := trel1_inv hrel; subst hcv
      exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
        (armMovImm_wp d ((-cv).setWidth 64) s)
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
        (fun hn32 => by subst hn32; rfl)) h32 (by simpa [OpCode.wp, lift1] using hwp)
    | gpr r => cases r with | SP => simp at hc | reg rx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using (trel1_inv hrel).2
      exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
        (by rw [emitClean_cons, emitClean_nil]; exact armSubNegDir_wp (armWidthOf n) d rx s)
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
          BitVec.setWidth_setWidth_of_le _ hnw, hrx])
        (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx]))
        h32 (by simpa [OpCode.wp, lift1] using hwp)
  case «not».refl t =>
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try (dsimp only [armOpIns] at hc; cases hc)
    all_goals have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
    · rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨a, ⟨⟩⟩
      dsimp only [armOpIns, armBoolOpIns] at hc
      cases pa with
      | vec vr => exact vr.elim
      | imm cb =>
        rcases Option.some.inj hc with ⟨rfl, rfl⟩
        have hcb : cb = a := trel1_inv hrel; subst hcb
        refine armKeepFin1 rfl d _ rfl (rv := !cb)
          (armWp_mono (armMovImm_wp d (BitVec.ofNat 64 (!cb).toNat) s) ?_)
          (by simpa [OpCode.wp, lift1] using hwp)
        rintro s' rfl
        exact ⟨by simp [GprHolds, get_wr_same],
          fun _ => abiGprHolds_bool_01' (get_wr_same s d _), rfl,
          frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
      | flag cond =>
        rcases Option.some.inj hc with ⟨rfl, rfl⟩
        have hpc : cond.interp s.status = a := trel1_inv hrel
        refine armKeepFin1 rfl d _ rfl (rv := !a) (armWp_mono (by
          rw [emitClean_cons, emitClean_nil]; exact armCset64_wp d (armNegCond cond) s) ?_)
          (by simpa [OpCode.wp, lift1] using hwp)
        rintro s' rfl
        refine ⟨by simp [GprHolds, get_wr_same, armNegCond_interp, hpc],
          fun _ => abiGprHolds_bool_01' (by simp [get_wr_same, armNegCond_interp, hpc]), rfl,
          frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
      | gpr r => cases r with | SP => simp at hc | reg rx =>
        rcases Option.some.inj hc with ⟨rfl, rfl⟩
        have hrx : (s.regs.getXReg rx).toBitVec.setWidth 8 = BitVec.ofNat 8 a.toNat := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using trel1_inv hrel
        refine armKeepFin1 rfl d _ rfl (rv := !a) (armWp_mono (by
          rw [emitClean_cons, emitClean_nil]
          exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
            simp only [t_step_simp, ConstExpr.interp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64,
              RegWidth.bits]
            exact hk _ rfl) ?_) (by simpa [OpCode.wp, lift1] using hwp)
        rintro s' rfl
        refine ⟨?_, (fun hz => by cases hz), rfl,
          frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hdS⟩
        simp only [GprHolds, get_reg, Reg64s.getXReg_setXReg_same]
        rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), setWidth8_xor,
          BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), hrx]
        cases a <;> decide
    · rename_i n
      rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩
      dsimp only [armOpIns] at hc; split at hc
      · simp at hc
      rename_i hn; replace hn := not_not_eq_true hn
      simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
      have hn64 := mem_armWidths_le_64 hn; have hnw := mem_armWidths_le_armWidth hn
      have h32 : armZeroExtOp (.not (.bits n)) (pa, ()) (.gpr (.reg d), ()) = true →
          n = 32 := fun hz => by
        rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> first | rfl | cases hz
      cases pa with
      | vec vr => exact vr.elim
      | imm cv =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; have hcv : cv = va := trel1_inv hrel; subst hcv
        exact armKeepFinBits rfl d _ rfl (rv := ~~~cv) (armWrDst_scr_of_eq hn64 d hdS hscr
          (armMovImm_wp d ((~~~cv).setWidth 64) s)
          (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
          (fun hn32 => by subst hn32; rfl)) h32 (by simpa [OpCode.wp, lift1] using hwp)
      | gpr r => cases r with | SP => simp at hc | reg rx =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using (trel1_inv hrel).2
        exact armKeepFinBits rfl d _ rfl (rv := ~~~va) (armWrDst_scr_of_eq hn64 d hdS hscr
          (by rw [emitClean_cons, emitClean_nil]; exact armOrnNotDir_wp (armWidthOf n) d rx s)
          (by apply BitVec.eq_of_getLsbD_eq; intro i hi
              rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp [hi, armWidthOf, ← hrx])
          (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx]))
          h32 (by simpa [OpCode.wp, lift1] using hwp)
  all_goals
    rename_i t
    rcases dsts with ⟨⟨d | _⟩ | vr | _, ⟨⟩⟩ <;> try exact False.elim vr.elim
    all_goals try cases t
    all_goals try (dsimp only [armOpIns] at hc; cases hc)
    all_goals try simp at hkeep
    rename_i n
    have hdS : XRegOrSp.reg d ∉ armScratch := hdsts (.reg d) (by simp [tupDstGprs])
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
    cases pa with
    | vec vr => exact vr.elim
    | imm _ => simp at hkeep
    | gpr r => cases r with | SP => simp at hkeep | reg ra =>
      cases pb with
      | vec vr => exact vr.elim
      | gpr _ => simp at hkeep
      | imm cb =>
        have hn : n ∈ [8, 16, 32, 64] := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hkeep
          simp [hkeep]
        have hn64 := mem_armWidths_le_64 hn
        have hnw := mem_armWidths_le_armWidth hn
        have ⟨hpa, hpb⟩ := trel2_inv hrel
        have hcb : cb = vb := hpb
        have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
          simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
        have hmem : (![8, 16, 32, 64].contains n) = false := by
          rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> rfl
        dsimp only [armOpIns, armShiftOpIns] at hc
        simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hc
        rcases mem_armWidths hn with rfl | rfl | rfl | rfl
        · -- n = 8
          simp only [show (8 == 32 || 8 == 64) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          have hra32 : ((s.regs.getXReg ra).toBitVec.setWidth 32).setWidth 8 = va := by
            rwa [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
          first
          | (by_cases hamt0 : (cb.toNat % 8 == 0) = true
             · simp only [hamt0, ↓reduceIte]
               have hz : vb.toNat % 8 = 0 := by rw [← hcb]; exact beq_iff_eq.mp hamt0
               exact armKeepFinBits rfl d _ rfl (rv := va <<< (vb.toNat % 8)) (armWrDst_scr_of_eq hn64 d hdS hscr
                 (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp .W32 d ra s)
                 (by simp only [RegWidth.bits, MemWidth.bits]
                     rw [BitVec.setWidth_setWidth_of_le _ hn64, hra32, hz, BitVec.shiftLeft_zero])
                 (fun h => by cases h)) (fun hz => by dsimp only [armZeroExtOp] at hz; cases hz)
                 (by simpa [OpCode.wp, lift2] using hwp)
             · simp only [hamt0, Bool.false_eq_true, ↓reduceIte]
               have hamt : cb.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
               have hpos : 0 < cb.toNat % 8 :=
                 Nat.pos_of_ne_zero fun h => hamt0 (beq_iff_eq.mpr h)
               exact armKeepFinBits rfl d _ rfl (rv := va <<< (vb.toNat % 8)) (armWrDst_scr_of_eq hn64 d hdS hscr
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
                 (fun h => by cases h)) (fun hz => by dsimp only [armZeroExtOp] at hz; cases hz)
                 (by simpa [OpCode.wp, lift2] using hwp))
          | (refine armKeepFin1 rfl d _ rfl (rv := va >>> (vb.toNat % 8))
               (armWp_mono (by
                 rw [emitClean_cons, emitClean_nil]
                 exact armDirFallsTo_wp (Q := fun s' =>
                   s' = wr s d ((va >>> (cb.toNat % 8)).setWidth 64))
                   fun {_} p next jmp Q hk => by
                     simp only [t_step_simp]
                     rw [ubfm_lshr_subword (Or.inl rfl) _ hra32 (Nat.mod_lt _ (by decide)),
                       ← setWidth64_of_zext (by decide : 8 ≤ 32)]
                     exact hk _ rfl) ?_) (by simpa [OpCode.wp, lift2] using hwp)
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
                (fun h => by cases h)) (fun hz => by dsimp only [armZeroExtOp] at hz; cases hz)
              (by simpa [OpCode.wp, lift2] using hwp))
        · -- n = 16
          simp only [show (16 == 32 || 16 == 64) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          have hra32 : ((s.regs.getXReg ra).toBitVec.setWidth 32).setWidth 16 = va := by
            rwa [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32)]
          first
          | (by_cases hamt0 : (cb.toNat % 16 == 0) = true
             · simp only [hamt0, ↓reduceIte]
               have hz : vb.toNat % 16 = 0 := by rw [← hcb]; exact beq_iff_eq.mp hamt0
               exact armKeepFinBits rfl d _ rfl (rv := va <<< (vb.toNat % 16)) (armWrDst_scr_of_eq hn64 d hdS hscr
                 (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp .W32 d ra s)
                 (by simp only [RegWidth.bits, MemWidth.bits]
                     rw [BitVec.setWidth_setWidth_of_le _ hn64, hra32, hz, BitVec.shiftLeft_zero])
                 (fun h => by cases h)) (fun hz => by dsimp only [armZeroExtOp] at hz; cases hz)
                 (by simpa [OpCode.wp, lift2] using hwp)
             · simp only [hamt0, Bool.false_eq_true, ↓reduceIte]
               have hamt : cb.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
               have hpos : 0 < cb.toNat % 16 :=
                 Nat.pos_of_ne_zero fun h => hamt0 (beq_iff_eq.mpr h)
               exact armKeepFinBits rfl d _ rfl (rv := va <<< (vb.toNat % 16)) (armWrDst_scr_of_eq hn64 d hdS hscr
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
                 (fun h => by cases h)) (fun hz => by dsimp only [armZeroExtOp] at hz; cases hz)
                 (by simpa [OpCode.wp, lift2] using hwp))
          | (refine armKeepFin1 rfl d _ rfl (rv := va >>> (vb.toNat % 16))
               (armWp_mono (by
                 rw [emitClean_cons, emitClean_nil]
                 exact armDirFallsTo_wp (Q := fun s' =>
                   s' = wr s d ((va >>> (cb.toNat % 16)).setWidth 64))
                   fun {_} p next jmp Q hk => by
                     simp only [t_step_simp]
                     rw [ubfm_lshr_subword (Or.inr rfl) _ hra32 (Nat.mod_lt _ (by decide)),
                       ← setWidth64_of_zext (by decide : 16 ≤ 32)]
                     exact hk _ rfl) ?_) (by simpa [OpCode.wp, lift2] using hwp)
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
                (fun h => by cases h)) (fun hz => by dsimp only [armZeroExtOp] at hz; cases hz)
              (by simpa [OpCode.wp, lift2] using hwp))
        · -- n = 32
          simp only [show (32 == 32 || 32 == 64) = true from rfl, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          by_cases hamt0 : (cb.toNat % 32 == 0) = true
          · simp only [hamt0, ↓reduceIte]
            have hz : vb.toNat % 32 = 0 := by rw [← hcb]; exact beq_iff_eq.mp hamt0
            exact armKeepFinBits rfl d _ rfl (rv := va) (armWrDst_scr_of_eq hn64 d hdS hscr
              (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp .W32 d ra s)
              (by simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64,
                BitVec.setWidth_eq, hra])
              (fun _ => by simp only [RegWidth.bits, MemWidth.bits, hra]))
              (fun _ => rfl) (by simpa [OpCode.wp, lift2, hz] using hwp)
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
          simp only [show (64 == 32 || 64 == 64) = true from rfl, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          by_cases hamt0 : (cb.toNat % 64 == 0) = true
          · simp only [hamt0, ↓reduceIte]
            have hz : vb.toNat % 64 = 0 := by rw [← hcb]; exact beq_iff_eq.mp hamt0
            exact armKeepFinBits rfl d _ rfl (rv := va) (armWrDst_scr_of_eq hn64 d hdS hscr
              (by rw [emitClean_cons, emitClean_nil]; exact armMovRegDir_wp .W64 d ra s)
              (by rw [BitVec.setWidth_eq] at hra; simp only [RegWidth.bits, MemWidth.bits,
                BitVec.setWidth_eq, hra])
              (fun h => by cases h)) (fun hz => by dsimp only [armZeroExtOp] at hz; cases hz)
              (by simpa [OpCode.wp, lift2, hz] using hwp)
          · simp only [hamt0, Bool.false_eq_true, ↓reduceIte]
            first
            | exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
                (by rw [emitClean_cons, emitClean_nil]
                    exact armShiftImmDir_wp .shl .W64 d ra (cb.toNat % 64)
                      (Nat.mod_lt _ (by decide)) s)
                (by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb,
                  BitVec.setWidth_eq, BitVec.setWidth_eq]; rfl)
                (fun h => by cases h)) (fun hz => by dsimp only [armZeroExtOp] at hz; cases hz) hwp
            | exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
                (by rw [emitClean_cons, emitClean_nil]
                    exact armShiftImmDir_wp .lshr .W64 d ra (cb.toNat % 64)
                      (Nat.mod_lt _ (by decide)) s)
                (by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb,
                  BitVec.setWidth_eq, BitVec.setWidth_eq]; rfl)
                (fun h => by cases h)) (fun hz => by dsimp only [armZeroExtOp] at hz; cases hz) hwp
            | exact armKeepFinBits rfl d _ rfl (armWrDst_scr_of_eq hn64 d hdS hscr
                (by rw [emitClean_cons, emitClean_nil]
                    exact armShiftImmDir_wp .ashr .W64 d ra (cb.toNat % 64)
                      (Nat.mod_lt _ (by decide)) s)
                (by simp only [RegWidth.bits, MemWidth.bits]; rw [hra, hcb,
                  BitVec.setWidth_eq, BitVec.setWidth_eq]; rfl)
                (fun h => by cases h)) (fun hz => by dsimp only [armZeroExtOp] at hz; cases hz) hwp

/-! ## 4. Scratch-Aware ALU / Compare / Select Helper `armOpScr_alu_spec` (`OPT-7b`) -/

theorem armOpScr_bin_spec {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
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
          · exfalso; apply hzAnd; refine ⟨rfl, ?_, hz⟩
            dsimp only [armZeroExtOp] at hz
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne h32,
              Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
            exact hz.1
        | lshr _ => exact absurd rfl hbk.2
        | _ =>
          dsimp only [armZeroExtOp] at hz
          exact beq_iff_eq.mp (by simpa using hz)
      subst hn32
      exact ⟨by decide, hg.2 rfl⟩
    · simpa [tupDstGprs] using hfr


theorem armOpScr_cmp_spec {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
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

theorem armOpScr_sel_spec {h : Host} {k n : Nat} {scr : List (Reg × BitVec 64)}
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
    dsimp only [armZeroExtOp] at hz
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
  split at hc
  · cases hc
  · rename_i hw3264
    have hw : w = 32 ∨ w = 64 := by
      cases h32 : (w == 32) <;> cases h64 : (w == 64) <;> simp_all
    have hw64 : w ≤ 64 := by rcases hw with rfl | rfl <;> decide
    have hww : w = (armWidthOf w).bits := by rcases hw with rfl | rfl <;> rfl
    have hsc_lt : sc.shift < (armWidthOf w).bits := by
      have h1 : sc.shift ≤ 3 := by cases sc <;> decide
      have h2 : 3 < (armWidthOf w).bits := by rcases hw with rfl | rfl <;> decide
      omega
    cases rd with
    | SP => simp at hc
    | reg d =>
      cases idx with
      | SP => simp at hc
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
          | SP => simp at hc
          | reg rb =>
            have hrb : (s.regs.getXReg rb).toBitVec.setWidth w = vb := by
              simpa [GprHolds, armMach, get_reg] using (hvb (.reg rb) rfl).2
            have hrb16 : XRegOrSp.reg rb ≠ XRegOrSp.reg .X16 :=
              fun e => hbase (.reg rb) rfl (e ▸ x16_mem_scratch)
            have hri16 : XRegOrSp.reg ri ≠ XRegOrSp.reg .X16 :=
              fun e => hidx (e ▸ x16_mem_scratch)
            dsimp only at hc
            split at hc
            · rename_i hdisp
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
            · obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
              by_cases hw64Eq : w == 64
              · have hw64' : w = 64 := beq_iff_eq.mp hw64Eq; subst hw64'
                simp only [hw64Eq, ↓reduceIte] at hc'
                have hrb' : (s.regs.getXReg rb).toBitVec = vb := by
                  simpa [BitVec.setWidth_eq] using hrb
                have hri' : (s.regs.getXReg ri).toBitVec = vi := by
                  simpa [BitVec.setWidth_eq] using hri
                by_cases hsaEq : sa == some (.idxShift false (.reg rb) (.reg ri) sc)
                · simp only [hsaEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc'
                  rcases hc' with ⟨rfl, rfl, rfl⟩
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
                · have hsaNe : (sa == some (.idxShift false (.reg rb) (.reg ri) sc)) = false :=
                    Bool.eq_false_iff.mpr hsaEq
                  simp only [hsaNe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                    Prod.mk.injEq] at hc'
                  rcases hc' with ⟨rfl, rfl, rfl⟩
                  let key : ScrAddr Reg := .idxShift false (.reg rb) (.reg ri) sc
                  rw [emitClean_cons, emitClean_cons, emitClean_nil]
                  refine armWp_cons (mkSft_wp .X16 rb hrb) ?_
                  rintro s₁ rfl
                  have hs1_16 : ((wr s .X16 ((vb + (vi <<< sc.shift)).setWidth 64)).regs.getXReg
                      .X16).toBitVec.setWidth 64 = vb + (vi <<< sc.shift) := by
                    rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq,
                      BitVec.setWidth_eq]
                  have hk16eval : armMach.getGpr (wr s .X16 ((vb + (vi <<< sc.shift)).setWidth 64))
                      (.reg .X16) = key.eval (armMach.getGpr (wr s .X16
                        ((vb + (vi <<< sc.shift)).setWidth 64))) := by
                    let v16 : BitVec 64 := (vb + (vi <<< sc.shift)).setWidth 64
                    have hkb : get (wr s .X16 v16) (.reg rb) = get s (.reg rb) :=
                      getGpr_wr_ne s .X16 v16 hrb16
                    have hki : get (wr s .X16 v16) (.reg ri) = get s (.reg ri) :=
                      getGpr_wr_ne s .X16 v16 hri16
                    change get (wr s .X16 v16) (.reg .X16) = key.eval (get (wr s .X16 v16))
                    dsimp only [key, ScrAddr.eval, v16]
                    rw [hkb, hki, get_wr_same, BitVec.setWidth_eq, get_reg, get_reg, hrb', hri']
                  have hsa1 : ScrAddrOk armMach armScratch (some (.reg .X16)) (some key)
                      (wr s .X16 ((vb + (vi <<< sc.shift)).setWidth 64)) := by
                    refine ⟨.reg .X16, rfl, x16_mem_scratch, fun r hr => ?_, hk16eval⟩
                    simp only [key, ScrAddr.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl
                    · exact hbase (.reg rb) rfl
                    · exact hidx
                  simpa [emitClean_cons, emitClean_nil, Option.isSome_some] using
                    armLeaArithScr_disp_wp hw d .X16 (disp.toBitVec.setWidth 64) hadd hrd
                      (frame_wr .X16 _ x16_mem_scratch maskNone) hs1_16 rfl hsa1
              · simp only [hw64Eq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at hc'
                rcases hc' with ⟨rfl, rfl, rfl⟩
                rw [emitClean_cons, emitClean_cons, emitClean_nil]
                refine armWp_cons (mkSft_wp .X16 rb hrb) ?_
                rintro s₁ rfl
                simpa [emitClean_cons, emitClean_nil, Option.isSome_some] using
                  armLeaArithScr_disp_wp hw d .X16 (disp.toBitVec.setWidth w) hadd hrd
                    (frame_wr .X16 _ x16_mem_scratch maskNone)
                    (by rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
                      BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq])
                    rfl (saOut := none) trivial
        | none =>
          dsimp only at hc
          split at hc
          · rename_i hsh0b
            have hsh0 : sc.shift = 0 := beq_iff_eq.mp hsh0b
            have hsh_eval : (0#w + (vi <<< sc.shift)) = vi := by
              simp [hsh0, BitVec.shiftLeft_zero, BitVec.zero_add]
            split at hc
            · rename_i hdisp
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
            · obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
              rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
              have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
              simpa [hsh_eval] using
                armLeaArithScr_disp_wp hw d ri (disp.toBitVec.setWidth w) hadd hrd hfr0 hri rfl
                  hsa
          · have haw32 : armWidthOf 32 = .W32 := rfl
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
            split at hc
            · rename_i hdisp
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
            · obtain ⟨addDisp, hadd, hc'⟩ := Option.bind_eq_some_iff.mp hc
              rcases Option.some.inj hc' with ⟨rfl, rfl, rfl⟩
              rw [emitClean_cons, emitClean_cons, emitClean_nil]
              refine armWp_cons (mkUbfm_wp .X16) ?_
              rintro s₁ rfl
              simpa [emitClean_cons, emitClean_nil, Option.isSome_none, BitVec.zero_add] using
                armLeaArithScr_disp_wp hw d .X16 (disp.toBitVec.setWidth w) hadd hrd
                  (frame_wr .X16 _ x16_mem_scratch maskNone)
                  (by rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
                    BitVec.setWidth_setWidth_of_le _ hw64, BitVec.setWidth_eq])
                  rfl (saOut := none) trivial

theorem armLeaArithScr_spec {fn h k sa w base? idx sc disp rd c clob saOut vb vi s post}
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

theorem armLeaArithScr_noLab {sa w base? idx sc disp rd c clob saOut}
    (hc : armLeaArithScr sa w base? idx sc disp rd = some (c, clob, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  dsimp only [armLeaArithScr] at hc
  obtain ⟨⟨ci, cl', sa'⟩, _, h⟩ := Option.map_eq_some_iff.mp hc
  have h1 := (Prod.mk.inj h).1
  dsimp only at h1; rw [← h1]
  exact emitClean_noLab ci l

private theorem armExtendAmount?_some' {sh : Nat} {amt : ExtendAmount}
    (h : armExtendAmount? sh = some amt) : armExtendAmountToNat amt = sh := by
  rcases sh with _ | _ | _ | _ | _ | _ <;> simp [armExtendAmount?] at h <;> subst h <;> rfl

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
            refine armWp_cons (armUbfmZextShiftDir_wp' .X16 ri shift h32 s) ?_
            rintro s₁ rfl
            have hs1_16 : ((wr s .X16 (((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<<
                shift)).regs.getXReg .X16).toBitVec.setWidth 64 = vi.setWidth 64 <<< shift := by
              rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq, hri]
            have hwp := armLeaArithScr_disp_wp (.inr rfl) d .X16 (disp.toBitVec.setWidth 64) hadd
              (baseVal := vi.setWidth 64 <<< shift) hrd (frame_wr .X16 _ x16_mem_scratch maskNone)
              hs1_16 rfl (saOut := none) trivial
            refine armWp_mono hwp ?_
            rintro s' ⟨hg, hm, hfr, _⟩
            dsimp only
            exact ⟨by simpa [BitVec.setWidth_eq] using hg.holds, hm, hfr, trivial⟩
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
          · simp only [hdisp, Bool.false_eq_true, ↓reduceIte,
              Option.bind_eq_some_iff] at hc
            rcases hc with ⟨addDisp, hadd, hc⟩
            cases hsc : AddrScale.ofShift? shift with
            | none =>
              rw [hsc] at hc; dsimp only at hc
              rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
              rw [emitClean_cons, emitClean_cons, emitClean_nil]
              refine armWp_cons (armAddUxtwDir_wp .X16 rb ri amt s) ?_
              rintro s₁ hs₁; subst hs₁
              let v16 : BitVec 64 := (s.regs.getXReg rb).toBitVec +
                ((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<<
                  armExtendAmountToNat amt
              have hs1_16 : ((wr s .X16 v16).regs.getXReg .X16).toBitVec.setWidth 64 =
                  vb + (vi.setWidth 64 <<< shift) := by
                dsimp only [v16]
                rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq,
                  hrb, hri, hamtNat]
              have hwp := armLeaArithScr_disp_wp (.inr rfl) d .X16 (disp.toBitVec.setWidth 64) hadd
                hrd (frame_wr .X16 v16 x16_mem_scratch maskNone) hs1_16 rfl (saOut := none)
                trivial
              refine armWp_mono hwp ?_
              rintro s' ⟨hg, hm, hfr, _⟩
              dsimp only
              exact ⟨by simpa [BitVec.setWidth_eq] using hg.holds, hm, hfr, trivial⟩
            | some sc =>
              rw [hsc] at hc; dsimp only at hc
              have hscShift : sc.shift = shift := by
                rcases shift with _ | _ | _ | _ | _ <;> simp [AddrScale.ofShift?] at hsc <;>
                  (try subst hsc) <;> rfl
              by_cases hsaEq : sa == some (.idxShift true (.reg rb) (.reg ri) sc)
              · simp only [hsaEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨rfl, rfl, rfl⟩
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
                simp only [hsaNe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at hc
                rcases hc with ⟨rfl, rfl, rfl⟩
                let key : ScrAddr Reg := .idxShift true (.reg rb) (.reg ri) sc
                rw [emitClean_cons, emitClean_cons, emitClean_nil]
                refine armWp_cons (armAddUxtwDir_wp .X16 rb ri amt s) ?_
                rintro s₁ rfl
                let v16 : BitVec 64 := (s.regs.getXReg rb).toBitVec +
                  ((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<<
                    armExtendAmountToNat amt
                have hval16 : v16 = vb + (vi.setWidth 64 <<< shift) := by
                  dsimp only [v16]; rw [hrb, hri, hamtNat]
                have hk16eval : armMach.getGpr (wr s .X16 v16) (.reg .X16) =
                    key.eval (armMach.getGpr (wr s .X16 v16)) := by
                  have hkb : get (wr s .X16 v16) (.reg rb) = get s (.reg rb) :=
                    getGpr_wr_ne s .X16 v16 hrb16
                  have hki : get (wr s .X16 v16) (.reg ri) = get s (.reg ri) :=
                    getGpr_wr_ne s .X16 v16 hri16
                  change get (wr s .X16 v16) (.reg .X16) = key.eval (get (wr s .X16 v16))
                  dsimp only [key, ScrAddr.eval]
                  rw [hkb, hki, get_wr_same, hscShift, hval16, get_reg, get_reg, hrb, hri]
                have hsa1 : ScrAddrOk armMach armScratch (some (.reg .X16)) (some key)
                    (wr s .X16 v16) := by
                  refine ⟨.reg .X16, rfl, x16_mem_scratch, fun r hr => ?_, hk16eval⟩
                  simp only [key, ScrAddr.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl
                  · exact hbase (.reg rb) rfl
                  · exact hidx
                have hwp := armLeaArithScr_disp_wp (.inr rfl) d .X16 (disp.toBitVec.setWidth 64)
                  hadd hrd (frame_wr .X16 v16 x16_mem_scratch maskNone)
                  (by rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq,
                    hval16]) rfl hsa1
                refine armWp_mono hwp ?_
                rintro s' ⟨hg, hm, hfr, hsa'⟩
                simpa [BitVec.setWidth_eq, Option.isSome_some] using ⟨hg.holds, hm, hfr, hsa'⟩

theorem armLeaArithZextScr_spec {fn h k sa base? idx shift disp rd c clob saOut vb vi s post}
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

theorem armLeaArithZextScr_noLab {sa base? idx shift disp rd c clob saOut}
    (hc : armLeaArithZextScr sa base? idx shift disp rd = some (c, clob, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  dsimp only [armLeaArithZextScr] at hc
  obtain ⟨⟨ci, cl', sa'⟩, _, h⟩ := Option.map_eq_some_iff.mp hc
  have h1 := (Prod.mk.inj h).1
  dsimp only at h1; rw [← h1]
  exact emitClean_noLab ci l


theorem armLeaArith_spec {h : Host} {k w : Nat} {base? : Option Reg} {idx : Reg}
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
  have hscr : armLeaArithScr none w base? idx sc disp rd = some (emitClean ci, cl', saOut) := by
    simp [armLeaArithScr, hci]
  exact (@armLeaArithScr_spec armLeaArithScr h k none w base? idx sc disp rd (emitClean ci) cl'
      saOut vb vi s post rfl hscr hbase hidx hrd trivial hvb hvi).conseq
    fun _ ⟨hg, _, hm, _⟩ _ => ⟨hg, hm⟩

theorem armLeaArith_zero32 (_ : armGpr.zeroUpper32LeaArith = true) {h : Host} {k : Nat}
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
  have hscr : armLeaArithScr none 32 base? idx sc disp rd = some (emitClean ci, cl', saOut) := by
    simp [armLeaArithScr, hci]
  exact (@armLeaArithScr_spec armLeaArithScr h k none 32 base? idx sc disp rd (emitClean ci) cl'
      saOut vb vi s post rfl hscr hbase hidx hrd trivial hvb hvi).conseq
    fun _ ⟨_, hz, hm, _⟩ _ => ⟨hz rfl rfl, hm⟩

theorem armLeaArith_noLab {w : Nat} {base? : Option Reg} {idx : Reg} {sc : AddrScale}
    {disp : Int64} {rd : Reg} {c : List Directive} {clob : FlagMask}
    (hc : armGpr.leaArith w base? idx sc disp rd = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab hc l

theorem armLeaArithZext_wp [Host] (base? : Option Reg) (idx : Reg) (shift : Nat)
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
      some (emitClean ci, cl', saOut) := by
    simp [armLeaArithZextScr, hci]
  exact armWp_mono (armLeaArithZextScr_wp hscr hbase hidx hrd trivial hvb hvi)
    fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩

theorem armLeaArithZext_spec {h : Host} {k : Nat} {base? : Option Reg} {idx : Reg}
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
      some (emitClean ci, cl', saOut) := by
    simp [armLeaArithZextScr, hci]
  exact (@armLeaArithZextScr_spec armLeaArithZextScr h k none base? idx shift disp rd
      (emitClean ci) cl' saOut vb vi s post rfl hscr hbase hidx hrd trivial hvb hvi).conseq
    fun _ ⟨hg, hm, _⟩ _ => ⟨hg, hm⟩

theorem armLeaArithZext_noLab {base? : Option Reg} {idx : Reg} {shift : Nat}
    {disp : Int64} {rd : Reg} {c : List Directive} {clob : FlagMask}
    (hc : armLeaArithZext base? idx shift disp rd = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab hc l

/-! ## `PureB` Bounds for `armMulHi` and `armLeaArith*` -/

theorem armMulHi_pureB {isSigned n pa pb rd c cl}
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

theorem armLeaArithScr_pureB {sa w base? idx sc disp rd ci cl sa'}
    (h : armLeaArithScr sa w base? idx sc disp rd = some (ci, cl, sa')) :
    PureB ci :=
  PureB.of_map3 h fun _ _ _ => armLeaArithScrIns_pure

theorem armLeaArith_pureB {w base? idx sc disp rd ci cl}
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

theorem armLeaArithZextScr_pureB {sa base? idx shift disp rd ci cl sa'}
    (h : armLeaArithZextScr sa base? idx shift disp rd = some (ci, cl, sa')) :
    PureB ci :=
  PureB.of_map3 h fun _ _ _ => armLeaArithZextScrIns_pure

theorem armLeaArithZext_pureB {base? idx shift disp rd ci cl}
    (h : armLeaArithZext base? idx shift disp rd = some (ci, cl)) :
    PureB ci :=
  PureB.of_emitCleanPair h fun _ _ hc => by
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨_, _, _⟩, h1, h2⟩
    cases h2; exact armLeaArithZextScrIns_pure h1

end LeanQbe.T.Arm64
