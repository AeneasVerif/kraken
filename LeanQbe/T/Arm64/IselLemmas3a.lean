module

public import LeanQbe.T.Arm64.IselLemmas30
public import LeanQbe.T.Arm64.IselLemmas31

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 3a

Shared non-flag post-Part-2 proofs unifying scratch and non-scratch specs:
`armMulHi_*`, `armSetcc_zext`, `armTestOp_zext`, `armOp_zext_non32_fallsTo`,
`armOpScr_keep_fallsTo`, `armOpScr_{bin,cmp,sel}_spec`, and `armLeaArith{,Zext}{,Scr}_*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open LeanQbe.T

public theorem armMulHi_spec {h : Host} {k : Nat} {isSigned : Bool} {n : Nat}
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

public theorem armMulHi_noLab {isSigned : Bool} {n : Nat} {pa pb : PArg Reg Empty ArmCond (.bits n)}
    {rd : Reg} {c : List Directive} {clob : FlagMask}
    (hc : armMulHi isSigned n pa pb rd = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab hc l


public theorem setWidth64_of_zext {m n : Nat} (hle : m ≤ n) (va : BitVec m) :
    va.setWidth 64 = (va.setWidth n).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hin : i < n
  · simp [hin]
  · have him : ¬ (i < m) := fun h => hin (Nat.lt_of_lt_of_le h hle)
    simp [hin, BitVec.getLsbD_of_ge va i (Nat.le_of_not_lt him)]

public theorem armSetcc_zext (_ : armGpr.zeroExtSetcc = true) {h : Host} {k : Nat}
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

public theorem armTestOp_zext (_ : armGpr.zeroExtBoolCmp = true) {h : Host} {k w : Nat} {neg : Bool}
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


public theorem armWrDst_scr_of_eq [Host] {c : List Directive} {n : Nat} (hn : n ≤ 64)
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

public theorem armZextOp_scr_wp [Host] {m n : Nat} (pa : PArg Reg Empty ArmCond (.bits m))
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

public theorem armOfBoolOp_scr_wp [Host] {n : Nat} (pa : PArg Reg Empty ArmCond .bool)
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

public theorem armSextOp_scr_wp [Host] {m n : Nat} (pa : PArg Reg Empty ArmCond (.bits m))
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

public theorem armTruncOp_scr_wp [Host] {m n : Nat} (pa : PArg Reg Empty ArmCond (.bits m))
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
      refine ⟨⟨hn64, by
          dsimp only [armMach]
          rw [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]⟩,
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

public theorem armBinOpScr_and816_abi_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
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
      dsimp only [armMach]; rw [get_wr_same, hcomm, hi0, BitVec.and_zero]
      rcases hn' with rfl | rfl <;> decide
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
      dsimp only [armMach]; rw [get_wr_same, hcomm]
      dsimp only [armBinEval, RegWidth.bits, MemWidth.bits]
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
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
        decide_true, Bool.true_and]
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

public theorem armOp_zext_non32_fallsTo {h : Host} {k : Nat} {sig : List Ty} {t0 : Ty}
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
      have hmn : m ≤ n := by
        dsimp only [armZextOpIns] at hc; split at hc
        · simp at hc
        · rename_i hok; replace hok := not_not_eq_true hok
          simp only [Bool.and_eq_true] at hok; exact Nat.le_of_ble_eq_true hok.2
      exact armFallsTo_of_wp
        (armWp_mono (armZextOp_scr_wp pa d hrd hc (trel1_inv hrel) hmn (scrOk_nil s))
          fun _ ⟨_, ha, hm, hfr, _⟩ => ⟨⟨⟨va.setWidth n, hwp, ha⟩, hm⟩,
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
          exact ⟨⟨⟨false, hresF ▸ hwp,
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
          fun _ ⟨habi, hm, hfr, _⟩ => ⟨⟨⟨va &&& vb, hwp, habi⟩,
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
          exact ⟨⟨⟨true, hresT ▸ hwp,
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
      have hnm : w ≤ m := by
        dsimp only [armTruncOpIns] at hc; split at hc
        · simp at hc
        · rename_i hok; replace hok := not_not_eq_true hok
          simp only [Bool.and_eq_true] at hok; exact Nat.le_of_ble_eq_true hok.2
      exact armFallsTo_of_wp (armWp_mono
        (armTruncOp_scr_wp pa d hrd hc (trel1_inv hrel) hnm (scrOk_nil s))
        fun _ ⟨_, habi, hm, hfr, _⟩ =>
          ⟨⟨⟨va.setWidth w, hwp, ⟨hw64, habi (Or.inr hnog)⟩⟩, hm⟩,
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
            ⟨⟨⟨va >>> (vb.toNat % w), hwp, habi⟩, hm⟩, hfr⟩)
      | _ => dsimp only [armZeroExtOp] at hz; cases hz
    | add _ | sub _ | mul _ | neg _ | shl _ | ashr _ | rotl _ | rotr _ | bswap _
    | select _ | bitcast _ _ _ | declassify _ =>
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


end LeanQbe.T.Arm64
