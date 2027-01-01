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

open LeanQbe.T Kraken.AArch64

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
  cases hok : (n == 32 || n == 64)
  · rw [hok] at hc; cases hc
  · rw [hok] at hc
    have hn' : n = 32 ∨ n = 64 := by
      cases h32 : (n == 32)
      · rw [h32, Bool.false_or] at hok; exact Or.inr (beq_iff_eq.mp hok)
      · exact Or.inl (beq_iff_eq.mp h32)
    have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
    cases rd with
    | SP => cases hc
    | reg dhi =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.bind_some, bind, Option.bind_eq_some_iff] at hc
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

private theorem eq64_of_le64 {n : Nat} (hn : n ∈ [8, 16, 32, 64]) (h : 64 ≤ n) : n = 64 := by
  rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd h (by decide)

private theorem armWrDst_scr_abi_of_eq [Host] {c : List Directive} {n : Nat} (hn : n ≤ 64)
    (d : XReg) (hdS : XRegOrSp.reg d ∉ armScratch) {scr : List (Reg × BitVec 64)}
    {s : MachineData} {val64 : BitVec 64} {target : BitVec n}
    (hscr : ScrOk armMach armScratch scr s)
    (hwp : _root_.Program.wp c (fun s' => s' = wr s d val64) (fun _ _ => False) s)
    (hval : val64 = target.setWidth 64) :
    _root_.Program.wp c (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) target ∧
      AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) target ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] maskNone ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s :=
  armWp_mono hwp fun s' hs' => by
    subst hs'
    have habi : AbiGprHolds (armMach.getGpr (wr s d val64) (.reg d)) (.bits n) target :=
      ⟨hn, (get_wr_same s d val64).trans hval⟩
    exact ⟨habi.toGprHolds, habi, rfl, frame_wr d _ List.mem_cons_self maskNone,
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
  dsimp only [armZextOpIns] at hc
  cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble m n)
  · rw [hok] at hc; cases hc
  · rw [hok] at hc
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] at hok
    have hn64 := mem_armWidths_le_64 hok.1.2
    cases pa with
    | vec vr => exact vr.elim
    | imm ca =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩; have hca : ca = va := hp; subst hca
      exact armWrDst_scr_abi_of_eq hn64 d hdS hscr (armMovImm_wp d ((ca.setWidth n).setWidth 64) s)
        rfl
    | gpr r => cases r with | SP => cases hc | reg rx =>
      have hrx : (s.regs.getXReg rx).toBitVec.setWidth m = va := hp.2
      rcases mem_armWidths hok.1.1 with rfl | rfl | rfl | rfl
      · rcases Option.some.inj hc with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
        exact armWrDst_scr_abi_of_eq hn64 d hdS hscr
          (armUbfmLow64_wp (m := 8) (by decide) (by decide) d rx s)
          (by rw [hrx, ← setWidth64_of_zext hle va])
      · rcases Option.some.inj hc with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
        exact armWrDst_scr_abi_of_eq hn64 d hdS hscr
          (armUbfmLow64_wp (m := 16) (by decide) (by decide) d rx s)
          (by rw [hrx, ← setWidth64_of_zext hle va])
      · rcases Option.some.inj hc with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
        exact armWrDst_scr_abi_of_eq hn64 d hdS hscr (armMovRegDir_wp .W32 d rx s)
          (by simp only [RegWidth.bits, MemWidth.bits]; rw [hrx, ← setWidth64_of_zext hle va])
      · rcases Option.some.inj hc with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
        obtain rfl := eq64_of_le64 hok.1.2 hle
        exact armWrDst_scr_abi_of_eq hn64 d hdS hscr (armMovRegDir_wp .W64 d rx s)
          (by simpa only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] using hrx)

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
  dsimp only [armOfBoolOpIns] at hc
  cases hn : [8, 16, 32, 64].contains n
  · rw [hn] at hc; cases hc
  · rw [hn] at hc
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    have hsw : BitVec.ofNat 64 b.toNat = (BitVec.ofNat n b.toNat).setWidth 64 := by
      cases b <;> rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> rfl
    cases pa with
    | vec vr => exact vr.elim
    | gpr r => cases r with | SP => cases hc | reg rx =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
      have hrx : (s.regs.getXReg rx).toBitVec.setWidth 8 = BitVec.ofNat 8 b.toNat := hp
      exact armWrDst_scr_abi_of_eq hn64 d hdS hscr
        (armUbfmLow64_wp (m := 8) (by decide) (by decide) d rx s)
        (by rw [hrx, ← hsw]; cases b <;> rfl)
    | imm cb =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩; have hcb : cb = b := hp; subst hcb
      exact armWrDst_scr_abi_of_eq hn64 d hdS hscr (armMovImm_wp d (BitVec.ofNat 64 cb.toNat) s) hsw
    | flag cond =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
      have hpc : cond.interp s.status = b := hp
      exact armWrDst_scr_abi_of_eq hn64 d hdS hscr (armCset64_wp d cond s) (by rw [hpc, hsw])

private theorem signExtend_setWidth_of_le {m n k : Nat} (hnk : n ≤ k) (va : BitVec m) :
    (va.signExtend k).setWidth n = va.signExtend n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi,
    Nat.lt_of_lt_of_le hi hnk, decide_true, Bool.true_and]

private theorem armSext_sbfm_scr_wp [Host] {m n : Nat} (hm0 : 0 < m) (hn : n ∈ [8, 16, 32, 64])
    (hmw : m ≤ (armWidthOf n).bits) (d rx : XReg) {scr : List (Reg × BitVec 64)}
    {va : BitVec m} {s : MachineData} (hdS : XRegOrSp.reg d ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s) (hrx : (s.regs.getXReg rx).toBitVec.setWidth m = va) :
    _root_.Program.wp (emitClean [armIselInsI (.SBFM (zr d (armWidthOf n)) (zr rx (armWidthOf n))
        0 (m - 1))]) (fun s' =>
      GprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va.signExtend n) ∧
      (n = 32 → armMach.getGpr s' (.reg d) = (va.signExtend n).setWidth 64) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' [.reg d] [] maskNone ∧
      ScrOk armMach armScratch scr s') (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  rw [emitClean_cons, emitClean_nil]
  exact armWrDst_scr_of_eq hn64 d hdS hscr (armSbfmLow_wp (armWidthOf n) hm0 hmw d rx s)
    (by rw [BitVec.setWidth_setWidth_of_le _ hn64, hrx,
          signExtend_setWidth_of_le (mem_armWidths_le_armWidth hn)])
    (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx])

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
  dsimp only [armSextOpIns] at hc
  cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble m n)
  · rw [hok] at hc; cases hc
  · rw [hok] at hc
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] at hok
    rcases hok with ⟨⟨hm, hn⟩, _⟩
    have hn64 := mem_armWidths_le_64 hn; have hnw := mem_armWidths_le_armWidth hn
    cases pa with
    | vec vr => exact vr.elim
    | imm ca =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩; have hca : ca = va := hp; subst hca
      exact armWrDst_scr_of_eq hn64 d hdS hscr (armMovImm_wp d ((ca.signExtend n).setWidth 64) s)
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
        (fun hn32 => by subst hn32; rfl)
    | gpr r => cases r with | SP => cases hc | reg rx =>
      have hrx : (s.regs.getXReg rx).toBitVec.setWidth m = va := hp.2
      rcases mem_armWidths hm with rfl | rfl | rfl | rfl
      · rcases Option.some.inj hc with ⟨rfl, rfl⟩
        exact armSext_sbfm_scr_wp (by decide) hn (Nat.le_trans hle hnw) d rx hdS hscr hrx
      · rcases Option.some.inj hc with ⟨rfl, rfl⟩
        exact armSext_sbfm_scr_wp (by decide) hn (Nat.le_trans hle hnw) d rx hdS hscr hrx
      · rcases Option.some.inj hc with ⟨rfl, rfl⟩
        exact armSext_sbfm_scr_wp (by decide) hn (Nat.le_trans hle hnw) d rx hdS hscr hrx
      · rcases Option.some.inj hc with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
        obtain rfl := eq64_of_le64 hn hle
        exact armWrDst_scr_of_eq hn64 d hdS hscr (armMovRegDir_wp .W64 d rx s)
          (by simpa only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq,
                BitVec.signExtend_eq] using hrx)
          (fun h => by cases h)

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
  dsimp only [armTruncOpIns] at hc
  cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble n m)
  · rw [hok] at hc; cases hc
  · rw [hok] at hc
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] at hok
    rcases hok with ⟨⟨_, hn⟩, _⟩
    have hn64 := mem_armWidths_le_64 hn
    have hnw := mem_armWidths_le_armWidth hn
    cases pa with
    | vec vr => exact vr.elim
    | imm ca =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; simp only [Machine.PArgHolds] at hp; subst hp
      refine armWp_mono (armMovImm_wp d ((ca.setWidth n).setWidth 64) s) ?_
      rintro s' rfl
      refine ⟨⟨hn64, by
          dsimp only [armMach]
          rw [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]⟩,
        fun _ => get_wr_same s d _, rfl, frame_wr d _ List.mem_cons_self maskNone,
        scrOk_wr_nonScr hscr hdS⟩
    | gpr r => cases r with | SP => cases hc | reg rx =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hc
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

private theorem armBoolImm_abi_wp [Host] (d : XReg) (res : Bool) {P : Tup Val [.bool] → Prop}
    {s : MachineData} (hP : P (res, ())) :
    _root_.Program.wp (emitClean (armMovImmI d (BitVec.ofNat 64 res.toNat))) (fun s' =>
      (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s :=
  armWp_mono (armMovImm_wp d (BitVec.ofNat 64 res.toNat) s) fun _ hs' => by
    subst hs'; exact ⟨⟨res, hP, abiGprHolds_bool_01' (get_wr_same s d _)⟩, rfl,
      frame_wr d _ List.mem_cons_self maskNone⟩

private theorem armBoolFlag_abi_wp [Host] (d : XReg) {res : Bool} (cond : ArmCond)
    {P : Tup Val [.bool] → Prop} {s : MachineData}
    (hcond : cond.interp s.status = res) (hP : P (res, ())) :
    _root_.Program.wp (emitClean [armCset64I d cond]) (fun s' =>
      (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s := by
  rw [emitClean_cons, emitClean_nil]
  refine armWp_mono (armCset64_wp d cond s) fun _ hs' => ?_
  subst hs'; exact ⟨⟨res, hP, abiGprHolds_bool_01' (by dsimp only [armMach]; rw [get_wr_same,
    hcond])⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩

private theorem armBoolArgIn_abi_wp [Host] {tmp : XReg} {pa : PArg Reg Empty ArmCond .bool}
    {v : Bool} {ca : List Instr} {ra : XReg} {sx : MachineData}
    (ha : armBoolArgInIns tmp pa = some (ca, ra)) (hp : armMach.PArgHolds sx .bool pa v)
    (hnp : pa.gprs = []) :
    _root_.Program.wp (emitClean ca) (fun s' =>
      (s'.regs.getXReg ra).toBitVec = BitVec.ofNat 64 v.toNat ∧
      s'.dmem = sx.dmem ∧ s'.status = sx.status ∧
      armMach.Frame armCondReads sx s' [.reg tmp] [] maskNone) (fun _ _ => False) sx := by
  cases pa with
  | vec vr => exact vr.elim
  | gpr _ => cases hnp
  | imm b =>
    rcases Option.some.inj ha with ⟨rfl, rfl⟩; have hb : b = v := hp; subst hb
    refine armWp_mono (armMovImm_wp tmp (BitVec.ofNat 64 b.toNat) sx) fun _ hs' => ?_
    subst hs'; exact ⟨by rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec], rfl, rfl,
      frame_wr tmp _ List.mem_cons_self maskNone⟩
  | flag c =>
    rcases Option.some.inj ha with ⟨rfl, rfl⟩; have hc : c.interp sx.status = v := hp
    rw [emitClean_cons, emitClean_nil]
    refine armWp_mono (armCset64_wp tmp c sx) fun _ hs' => ?_
    subst hs'; exact ⟨by rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, hc], rfl, rfl,
      frame_wr tmp _ List.mem_cons_self maskNone⟩

private theorem armBoolFallback2_abi_wp [Host] (d : XReg) (op : Operation .W32)
    (pa pb : PArg Reg Empty ArmCond .bool) {va vb : Bool} {ca cb : List Instr} {ra rb : XReg}
    {P : Tup Val [.bool] → Prop} {s : MachineData}
    (ha : armBoolArgInIns .X16 pa = some (ca, ra)) (hb : armBoolArgInIns .X17 pb = some (cb, rb))
    (hna : pa.gprs = []) (hnb : pb.gprs = [])
    (hpa : armMach.PArgHolds s .bool pa va) (hpb : armMach.PArgHolds s .bool pb vb)
    (res : Bool) (hP : P (res, ()))
    (hop : ∀ s₂ : MachineData,
      (s₂.regs.getXReg ra).toBitVec.setWidth 32 = BitVec.ofNat 32 va.toNat →
      (s₂.regs.getXReg rb).toBitVec.setWidth 32 = BitVec.ofNat 32 vb.toNat →
      _root_.Program.wp [Kraken.Directive.instr (armIselInsI op)]
        (fun s' => s' = wr s₂ d (BitVec.ofNat 64 res.toNat)) (fun _ _ => False) s₂) :
    _root_.Program.wp (emitClean (ca ++ cb ++ [armIselInsI op])) (fun s' =>
      (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s := by
  rw [emitClean_append, emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
  refine armWp_append (armBoolArgIn_abi_wp ha hpa hna) ?_
  rintro s₁ ⟨hra₁, hd₁, hst₁, hfr₁⟩
  have hpb₁ : armMach.PArgHolds s₁ .bool pb vb := by
    cases pb with
    | vec v => exact v.elim | gpr _ => cases hnb | imm _ => exact hpb
    | flag _ => simpa only [Machine.PArgHolds, armMach, Machine.evalCond, hst₁] using hpb
  refine armWp_append (armBoolArgIn_abi_wp hb hpb₁ hnb) ?_
  rintro s₂ ⟨hrb₂, hd₂, _, hfr₂⟩
  have h16 : ra = .X16 := by
    cases pa with
    | vec v => exact v.elim | gpr _ => cases hna
    | imm _ | flag _ => exact (Prod.mk.inj (Option.some.inj ha)).2.symm
  subst h16
  have hra₂ : (s₂.regs.getXReg .X16).toBitVec = BitVec.ofNat 64 va.toNat := by
    have hx := hfr₂.1 (.reg .X16) (fun h => by simp at h)
    simpa only [get_reg, hra₁] using hx
  have h32a : (s₂.regs.getXReg .X16).toBitVec.setWidth 32 = BitVec.ofNat 32 va.toNat := by
    rw [hra₂]; cases va <;> rfl
  have h32b : (s₂.regs.getXReg rb).toBitVec.setWidth 32 = BitVec.ofNat 32 vb.toNat := by
    rw [hrb₂]; cases vb <;> rfl
  refine armWp_mono (hop s₂ h32a h32b) fun _ hs' => ?_
  subst hs'
  exact ⟨⟨res, hP, abiGprHolds_bool_01' (get_wr_same s₂ d _)⟩, hd₂.trans hd₁,
    armFrame_scratch_wr (armFrame_scratch2 hfr₁ hfr₂) (frame_wr d _ List.mem_cons_self maskNone)⟩

private theorem armBoolCsetAndOr_wp [Host] (isOr : Bool) (d : XReg) (c1 c2 : ArmCond)
    {a b : Bool} {P : Tup Val [.bool] → Prop} {s : MachineData}
    (hpa : c1.interp s.status = a) (hpb : c2.interp s.status = b)
    (hP : P (if isOr then (a || b, ()) else (a && b, ()))) :
    _root_.Program.wp (emitClean (armCset64I .X16 c1 ::
        if isOr then [armIselInsI (.CSINC (zr d .W32) (zr .X16 .W32) (xzr .W32)
            (armNegCond c2).toKraken)]
        else [armIselInsI (.CSEL (zr d .W32) (zr .X16 .W32) (xzr .W32) c2.toKraken)]))
      (fun s' => (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s := by
  cases isOr
  · simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
    refine armWp_cons (armCset64_wp .X16 c1 s) ?_; rintro s₁ rfl; rw [hpa]
    refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr (wr s .X16
        (BitVec.ofNat 64 a.toNat)) d (BitVec.ofNat 64 (a && b).toNat))
      fun {_} _ _ _ _ hk => by
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits, Reg64s.getXReg_setXReg_same,
          UInt64.toBitVec_ofBitVec]
        have hc2 : c2.toKraken.interp s.status = b := hpb
        rw [hc2]; cases a <;> cases b <;> exact hk _ rfl) fun _ hs' => ?_
    subst hs'
    exact ⟨⟨a && b, hP, abiGprHolds_bool_01' (get_wr_same _ d _)⟩, rfl,
      armFrame_scratch_wr (frame_wr .X16 _ x16_mem_scratch maskNone)
        (frame_wr d _ List.mem_cons_self maskNone)⟩
  · simp only [↓reduceIte, emitClean_cons, emitClean_nil]
    refine armWp_cons (armCset64_wp .X16 c1 s) ?_; rintro s₁ rfl; rw [hpa]
    refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr (wr s .X16
        (BitVec.ofNat 64 a.toNat)) d (BitVec.ofNat 64 (a || b).toNat))
      fun {_} _ _ _ _ hk => by
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits, Reg64s.getXReg_setXReg_same,
          UInt64.toBitVec_ofBitVec]
        have hc2 : (armNegCond c2).toKraken.interp s.status = !b := by
          change (armNegCond c2).interp s.status = !b; rw [armNegCond_interp, hpb]
        rw [hc2]; cases a <;> cases b <;> exact hk _ rfl) fun _ hs' => ?_
    subst hs'
    exact ⟨⟨a || b, hP, abiGprHolds_bool_01' (get_wr_same _ d _)⟩, rfl,
      armFrame_scratch_wr (frame_wr .X16 _ x16_mem_scratch maskNone)
        (frame_wr d _ List.mem_cons_self maskNone)⟩

private theorem armBoolAndOr_abi_wp [Host] (isOr : Bool) (pa pb : PArg Reg Empty ArmCond .bool)
    (d : XReg) {a b : Bool} {c : List Instr} {clob : FlagMask} {P : Tup Val [.bool] → Prop}
    {s : MachineData} (hna : pa.gprs = []) (hnb : pb.gprs = [])
    (hco : armBoolAndOrIns isOr pa pb d = some (c, clob))
    (hpa : armMach.PArgHolds s .bool pa a) (hpb : armMach.PArgHolds s .bool pb b)
    (hP : P (if isOr then (a || b, ()) else (a && b, ()))) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  have flagImm : ∀ (cond : ArmCond) (cv : Bool) (fc : Bool),
      cond.interp s.status = fc →
      P (if isOr then (fc || cv, ()) else (fc && cv, ())) →
      (if cv == isOr then some (armMovImmI d (BitVec.ofNat 64 isOr.toNat), maskNone)
       else some ([armCset64I d cond], maskNone)) = some (c, clob) →
      _root_.Program.wp (emitClean c) (fun s' =>
        (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
    intro cond cv fc hfc hP' hci
    by_cases heq : cv == isOr
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci
      rcases hci with ⟨rfl, rfl⟩
      exact armBoolImm_abi_wp d isOr (by cases isOr <;> cases cv <;>
        first | exact absurd heq (by decide) | simpa using hP')
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci
      rcases hci with ⟨rfl, rfl⟩
      exact armBoolFlag_abi_wp d cond hfc (by cases isOr <;> cases cv <;>
        first | exact absurd (by decide) heq | simpa using hP')
  cases pa with
  | vec vr => exact vr.elim | gpr _ => cases hna
  | flag c1 => cases pb with
    | vec vr => exact vr.elim | gpr _ => cases hnb
    | imm cb =>
      have hcb : cb = b := hpb; subst hcb; exact flagImm c1 cb a hpa hP hco
    | flag c2 =>
      rcases Option.some.inj hco with ⟨rfl, rfl⟩
      by_cases h12 : c1 == c2
      · simp only [h12, ↓reduceIte]; have heq : c1 = c2 := beq_iff_eq.mp h12; subst heq
        have hv : a = b := hpa.symm.trans hpb; subst hv
        exact armBoolFlag_abi_wp d c1 hpa (by cases isOr <;> cases a <;> simpa using hP)
      · simp only [h12, Bool.false_eq_true, ↓reduceIte]
        by_cases hneg : c1 == armNegCond c2
        · simp only [hneg, ↓reduceIte]; have heq : c1 = armNegCond c2 := beq_iff_eq.mp hneg
          subst heq
          have hv : a = !b := by
            dsimp only [Machine.PArgHolds, Machine.evalCond, armMach] at hpa hpb
            rw [← hpa, ← hpb, armNegCond_interp]
          subst hv; exact armBoolImm_abi_wp d isOr (by cases isOr <;> cases b <;> simpa using hP)
        · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
          exact armBoolCsetAndOr_wp isOr d c1 c2 hpa hpb hP
  | imm ca => cases pb with
    | vec vr => exact vr.elim | gpr _ => cases hnb
    | flag c2 =>
      have hca : ca = a := hpa; subst hca
      have hP' : P (if isOr then (b || ca, ()) else (b && ca, ())) := by
        cases isOr <;> cases ca <;> cases b <;> exact hP
      exact flagImm c2 ca b hpb hP' hco
    | imm cb =>
      dsimp only [armBoolAndOrIns] at hco
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hco
      rcases hco with ⟨⟨ca', ra⟩, ha, ⟨cb', rb⟩, hb, rfl, rfl⟩
      cases isOr
      · refine armBoolFallback2_abi_wp d (.AND_s (zr d .W32) (zr ra .W32) (sh rb)) (.imm ca)
          (.imm cb) ha hb rfl rfl hpa hpb (a && b) hP fun s₂ h32a h32b =>
            armDirFallsTo_wp fun {_} _ _ _ _ hk => by
              simp only [t_step_simp, zr, Reg64s.setRegOrZr_reg32, Reg64s.getRegOrZr_reg32,
                Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero, MemWidth.bits, h32a, h32b]
              rw [show BitVec.zeroExtend 64 (BitVec.ofNat 32 a.toNat &&& BitVec.ofNat 32 b.toNat) =
                BitVec.ofNat 64 (a && b).toNat by cases a <;> cases b <;> rfl]
              exact hk _ rfl
      · refine armBoolFallback2_abi_wp d (.ORR_s (zr d .W32) (zr ra .W32) (sh rb)) (.imm ca)
          (.imm cb) ha hb rfl rfl hpa hpb (a || b) hP fun s₂ h32a h32b =>
            armDirFallsTo_wp fun {_} _ _ _ _ hk => by
              simp only [t_step_simp, zr, Reg64s.setRegOrZr_reg32, Reg64s.getRegOrZr_reg32,
                Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero, MemWidth.bits, h32a, h32b]
              rw [show BitVec.zeroExtend 64 (BitVec.ofNat 32 a.toNat ||| BitVec.ofNat 32 b.toNat) =
                BitVec.ofNat 64 (a || b).toNat by cases a <;> cases b <;> rfl]
              exact hk _ rfl

private theorem armBoolXor_abi_wp [Host] (pa pb : PArg Reg Empty ArmCond .bool) (d : XReg)
    {a b : Bool} {c : List Instr} {clob : FlagMask} {P : Tup Val [.bool] → Prop} {s : MachineData}
    (hna : pa.gprs = []) (hnb : pb.gprs = [])
    (hc : armBoolXorIns pa pb d = some (c, clob))
    (hpa : armMach.PArgHolds s .bool pa a) (hpb : armMach.PArgHolds s .bool pb b)
    (hP : P (a != b, ())) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  have hXorFb : ∀ {pa' pb' : PArg Reg Empty ArmCond .bool} {ca cb : List Instr} {ra rb : XReg},
      armBoolArgInIns .X16 pa' = some (ca, ra) → armBoolArgInIns .X17 pb' = some (cb, rb) →
      pa'.gprs = [] → pb'.gprs = [] →
      armMach.PArgHolds s .bool pa' a → armMach.PArgHolds s .bool pb' b →
      _root_.Program.wp (emitClean (ca ++ cb ++
        [armIselInsI (.EOR_s (zr d .W32) (zr ra .W32) (sh rb))])) (fun s' =>
        (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s :=
    fun {pa' pb' _ _ ra rb} ha hb hna' hnb' hpa' hpb' =>
      armBoolFallback2_abi_wp d (.EOR_s (zr d .W32) (zr ra .W32) (sh rb)) pa' pb' ha hb hna' hnb'
        hpa' hpb' (a != b) hP fun s₂ h32a h32b => armDirFallsTo_wp fun {_} _ _ _ _ hk => by
          simp only [t_step_simp, zr, Reg64s.setRegOrZr_reg32, Reg64s.getRegOrZr_reg32,
            Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero, MemWidth.bits, h32a, h32b]
          rw [show BitVec.zeroExtend 64 (BitVec.ofNat 32 a.toNat ^^^ BitVec.ofNat 32 b.toNat) =
            BitVec.ofNat 64 (a != b).toNat by cases a <;> cases b <;> rfl]
          exact hk _ rfl
  cases pa with
  | vec vr => exact vr.elim | gpr _ => cases hna
  | flag c1 => cases pb with
    | vec vr => exact vr.elim | gpr _ => cases hnb
    | imm cb =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩; have hcb : cb = b := hpb; subst hcb
      have hpc : c1.interp s.status = a := hpa
      cases cb
      · exact armBoolFlag_abi_wp d c1 hpc (by simpa using hP)
      · exact armBoolFlag_abi_wp d (armNegCond c1) (by rw [armNegCond_interp, hpc])
          (by simpa using hP)
    | flag c2 =>
      dsimp only [armBoolXorIns] at hc
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, rfl, rfl⟩
      exact hXorFb ha hb rfl rfl hpa hpb
  | imm ca => cases pb with
    | vec vr => exact vr.elim | gpr _ => cases hnb
    | flag c2 =>
      rcases Option.some.inj hc with ⟨rfl, rfl⟩; have hca : ca = a := hpa; subst hca
      have hpc : c2.interp s.status = b := hpb
      cases ca
      · exact armBoolFlag_abi_wp d c2 hpc (by simpa using hP)
      · exact armBoolFlag_abi_wp d (armNegCond c2) (by rw [armNegCond_interp, hpc])
          (by simpa using hP)
    | imm cb =>
      dsimp only [armBoolXorIns] at hc
      simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨⟨ca', ra⟩, ha, ⟨cb', rb⟩, hb, rfl, rfl⟩
      exact hXorFb ha hb rfl rfl hpa hpb

private theorem noGpr_pair {pa pb : PArg Reg Empty ArmCond .bool}
    (h : armHasNoGprArg (sig := [.bool, .bool]) (pa, pb, ()) = true) :
    pa.gprs = [] ∧ pb.gprs = [] := by
  cases pa with
  | vec v => exact v.elim | gpr _ => cases h
  | imm _ | flag _ =>
    cases pb with | vec v => exact v.elim | gpr _ => cases h | _ => exact ⟨rfl, rfl⟩

private theorem armBoolOpIns_cases {sig : List Ty} {code : OpCode sig [.bool]}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {d : XReg} {c : List Instr} {clob : FlagMask}
    (hc : armBoolOpIns code pas d = some (c, clob))
    {Goal : {sig : List Ty} → OpCode sig [.bool] → Tup (PArg Reg Empty ArmCond) sig → Prop}
    (hCopy : ∀ pa,
      armBoolOpIns (.copy .bool) (pa, ()) d = some (c, clob) → Goal (.copy .bool) (pa, ()))
    (hNot : ∀ pa,
      armBoolOpIns (.not .bool) (pa, ()) d = some (c, clob) → Goal (.not .bool) (pa, ()))
    (hAnd : ∀ pa pb,
      armBoolAndOrIns false pa pb d = some (c, clob) → Goal (.and .bool) (pa, pb, ()))
    (hOr : ∀ pa pb, armBoolAndOrIns true pa pb d = some (c, clob) → Goal (.or .bool) (pa, pb, ()))
    (hXor : ∀ pa pb, armBoolXorIns pa pb d = some (c, clob) → Goal (.xor .bool) (pa, pb, ())) :
    Goal code pas := by
  cases code with
  | copy _ => rcases pas with ⟨pa, ⟨⟩⟩; exact hCopy pa hc
  | not _ => rcases pas with ⟨pa, ⟨⟩⟩; exact hNot pa hc
  | and _ => rcases pas with ⟨pa, pb, ⟨⟩⟩; exact hAnd pa pb hc
  | or _ => rcases pas with ⟨pa, pb, ⟨⟩⟩; exact hOr pa pb hc
  | xor _ => rcases pas with ⟨pa, pb, ⟨⟩⟩; exact hXor pa pb hc
  | _ => cases hc

private theorem armBoolNoGpr_abi_wp [Host] {sig : List Ty} (code : OpCode sig [.bool])
    (pas : Tup (PArg Reg Empty ArmCond) sig) (d : XReg) {c : List Instr} {clob : FlagMask}
    {vs : Tup Val sig} {P : Tup Val [.bool] → Prop} {s : MachineData}
    (hnog : armHasNoGprArg pas = true) (hc : armBoolOpIns code pas d = some (c, clob))
    (hrel : TRel (armMach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  revert hnog hrel hwp
  refine armBoolOpIns_cases hc
    (Goal := fun {sig} code pas => ∀ (vs : Tup Val sig),
      armHasNoGprArg pas = true → TRel (armMach.PArgHolds s) pas vs → code.wp vs P →
      _root_.Program.wp (emitClean c) (fun s' =>
        (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s)
    ?_ ?_ ?_ ?_ ?_ vs
  · intro pa hci vs hnog hrel hwp; rcases vs with ⟨b, ⟨⟩⟩; have hpa := trel1_inv hrel
    cases pa with
    | vec vr => exact vr.elim | gpr _ => cases hnog
    | imm cb => rcases Option.some.inj hci with ⟨rfl, rfl⟩; have : cb = b := hpa; subst this
                exact armBoolImm_abi_wp d cb hwp
    | flag cond =>
      rcases Option.some.inj hci with ⟨rfl, rfl⟩; exact armBoolFlag_abi_wp d cond hpa hwp
  · intro pa hci vs hnog hrel hwp; rcases vs with ⟨a, ⟨⟩⟩; have hpa := trel1_inv hrel
    dsimp only [OpCode.wp, lift1] at hwp
    cases pa with
    | vec vr => exact vr.elim | gpr _ => cases hnog
    | imm cb => rcases Option.some.inj hci with ⟨rfl, rfl⟩; have : cb = a := hpa; subst this
                exact armBoolImm_abi_wp d (!cb) hwp
    | flag cond =>
      rcases Option.some.inj hci with ⟨rfl, rfl⟩
      have hpc : cond.interp s.status = a := hpa
      exact armBoolFlag_abi_wp d (armNegCond cond) (by rw [armNegCond_interp, hpc]) hwp
  · intro pa pb hci vs hnog hrel hwp; rcases vs with ⟨a, b, ⟨⟩⟩
    obtain ⟨hna, hnb⟩ := noGpr_pair hnog; obtain ⟨hpa, hpb⟩ := trel2_inv hrel
    exact armBoolAndOr_abi_wp false pa pb d hna hnb hci hpa hpb hwp
  · intro pa pb hci vs hnog hrel hwp; rcases vs with ⟨a, b, ⟨⟩⟩
    obtain ⟨hna, hnb⟩ := noGpr_pair hnog; obtain ⟨hpa, hpb⟩ := trel2_inv hrel
    exact armBoolAndOr_abi_wp true pa pb d hna hnb hci hpa hpb hwp
  · intro pa pb hci vs hnog hrel hwp; rcases vs with ⟨a, b, ⟨⟩⟩
    obtain ⟨hna, hnb⟩ := noGpr_pair hnog; obtain ⟨hpa, hpb⟩ := trel2_inv hrel
    exact armBoolXor_abi_wp pa pb d hna hnb hci hpa hpb hwp

private theorem ite_bool_false {α : Sort _} {a b : α} : (if false = true then a else b) = b := rfl

private theorem and_setWidth32_zext64 {n : Nat} (hnw32 : n ≤ 32) {x : BitVec 64} {vr imm : BitVec n}
    (hrx : x.setWidth n = vr) :
    (x.setWidth 32 &&& (imm.setWidth 64).setWidth 32).setWidth 64 = (vr &&& imm).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases hin : i < n
  · have hi32 : i < 32 := Nat.lt_of_lt_of_le hin hnw32
    have hbit := congrArg (fun z => z.getLsbD i) hrx
    simp only [BitVec.getLsbD_setWidth, hin, decide_true, Bool.true_and] at hbit
    simp only [hi32, decide_true, Bool.true_and, hbit]
  · have h0' : imm.getLsbD i = false := BitVec.getLsbD_of_ge imm i (Nat.le_of_not_lt hin)
    simp only [h0', Bool.and_false]

private theorem armBinOpScr_and816_regImm_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn' : n = 8 ∨ n = 16) (rx d : XReg) (imm vr : BitVec n) {ci : List Instr} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {s : MachineData} {P16 : Prop}
    (hd : XRegOrSp.reg d ∉ armScratch) (hscr : ScrOk armMach armScratch scr s)
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth n = vr)
    (hok : (imm == 0#n || (imm != ~~~0#n && armIsValidLogicalImm .W32 (imm.setWidth 64))) = true)
    (hci : (if imm == 0#n then some (armMovImmI d 0#64, maskNone, scr)
      else if imm == ~~~0#n then
        some ([armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh rx))], maskNone, scr)
      else if armIsValidLogicalImm .W32 (imm.setWidth 64) then do
        let dir ← armLogicImmDirI .and .W32 d rx (Int64.ofBitVec (imm.setWidth 64))
        some ([dir], maskNone, scr)
      else none) = some (ci, clob, scrOut)) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (vr &&& imm) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      ScrOk armMach armScratch scrOut s' ∧
      (P16 → s'.regs.getXReg .X16 = s.regs.getXReg .X16) ∧ clob = maskNone)
      (fun _ _ => False) s := by
  have ⟨hn64, hnw32⟩ : n ≤ 64 ∧ n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
  by_cases h0 : (imm == 0#n) = true
  · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci
    rcases hci with ⟨rfl, rfl, rfl⟩
    have hi0 : imm = 0#n := beq_iff_eq.mp h0
    refine armWp_mono (armMovImm_wp d 0#64 s) fun _ hs' => ?_; subst hs'
    refine ⟨⟨hn64, ?_⟩, rfl, frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hd,
      fun _ => Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hd).1, rfl⟩
    dsimp only [armMach]; rw [get_wr_same, hi0, BitVec.and_zero]
    rcases hn' with rfl | rfl <;> decide
  · simp only [h0, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    have hm1F : (imm == ~~~0#n) = false := beq_false_of_ne hok.1
    simp only [h0, hm1F, hok.2, Bool.false_eq_true, ↓reduceIte, armLogicImmDirI] at hci
    rcases Option.some.inj hci with ⟨rfl, rfl, rfl⟩
    rw [emitClean_cons, emitClean_nil]
    refine armWp_mono (armLogicImm_wp .and .W32 d rx (imm.setWidth 64) _ rfl s) fun _ hs' => ?_
    subst hs'
    refine ⟨⟨hn64, ?_⟩, rfl, frame_wr d _ List.mem_cons_self maskNone, scrOk_wr_nonScr hscr hd,
      fun _ => Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hd).1, rfl⟩
    dsimp only [armMach, armBinEval, RegWidth.bits, MemWidth.bits]
    rw [get_wr_same, and_setWidth32_zext64 hnw32 hrx]

private theorem armBinOpScrIns_and816_reg_imm {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn' : n = 8 ∨ n = 16) (rx : XReg) (cb : BitVec n) (d : XReg)
    (hok : (cb == 0#n || (cb != ~~~0#n && armIsValidLogicalImm .W32 (cb.setWidth 64))) = true) :
    armBinOpScrIns scr .and n (.gpr (.reg rx)) (.imm cb) d =
      (if cb == 0#n then some (armMovImmI d 0#64, maskNone, scr)
       else if cb == ~~~0#n then
         some ([armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh rx))], maskNone, scr)
       else if armIsValidLogicalImm .W32 (cb.setWidth 64) then do
         let dir ← armLogicImmDirI .and .W32 d rx (Int64.ofBitVec (cb.setWidth 64))
         some ([dir], maskNone, scr)
       else none) := by
  rcases hn' with rfl | rfl <;>
    (delta armBinOpScrIns
     rw [show (![8, 16, 32, 64].contains _) = false from rfl, ite_bool_false]
     cases h0 : (cb == 0#_)
     · simp only [h0, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
       have hm1F : (cb == ~~~0#_) = false := beq_false_of_ne hok.1
       change (if (cb == 0#_) = true then _ else if (cb == ~~~0#_) = true then _
         else if armIsValidLogicalImm .W32 (cb.setWidth 64) = true then _ else _) = _
       rw [h0, hm1F, hok.2]; rfl
     · change (if (cb == 0#_) = true then _ else _) = _
       rw [h0]; rfl)

private theorem armBinOpScrIns_and816_imm_reg {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn' : n = 8 ∨ n = 16) (ca : BitVec n) (ry : XReg) (d : XReg)
    (hok : (ca == 0#n || (ca != ~~~0#n && armIsValidLogicalImm .W32 (ca.setWidth 64))) = true) :
    armBinOpScrIns scr .and n (.imm ca) (.gpr (.reg ry)) d =
      (if ca == 0#n then some (armMovImmI d 0#64, maskNone, scr)
       else if ca == ~~~0#n then
         some ([armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh ry))], maskNone, scr)
       else if armIsValidLogicalImm .W32 (ca.setWidth 64) then do
         let dir ← armLogicImmDirI .and .W32 d ry (Int64.ofBitVec (ca.setWidth 64))
         some ([dir], maskNone, scr)
       else none) := by
  rcases hn' with rfl | rfl <;>
    (delta armBinOpScrIns
     rw [show (![8, 16, 32, 64].contains _) = false from rfl, ite_bool_false]
     cases h0 : (ca == 0#_)
     · simp only [h0, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
       have hm1F : (ca == ~~~0#_) = false := beq_false_of_ne hok.1
       change (if (ca == 0#_) = true then _ else if (ca == ~~~0#_) = true then _
         else if armIsValidLogicalImm .W32 (ca.setWidth 64) = true then _ else _) = _
       rw [h0, hm1F, hok.2]; rfl
     · change (if (ca == 0#_) = true then _ else _) = _
       rw [h0]; rfl)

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
  cases pa with
  | vec vr => exact vr.elim
  | gpr r1 => cases r1 with
    | SP => rcases hn' with rfl | rfl <;> cases hz
    | reg rx => cases pb with
      | vec vr => exact vr.elim
      | gpr _ => rcases hn' with rfl | rfl <;> cases hz
      | imm cb =>
        have hcb : cb = vb := hpb; subst hcb
        have hz' : (cb == 0#n ||
            (cb != ~~~0#n && armIsValidLogicalImm .W32 (cb.setWidth 64))) = true := by
          rcases hn' with rfl | rfl <;> exact hz
        rw [armBinOpScrIns_and816_reg_imm hn' rx cb d hz'] at hc
        exact armBinOpScr_and816_regImm_wp hn' rx d cb va hd hscr hpa.2 hz' hc
  | imm ca => cases pb with
    | vec vr => exact vr.elim
    | imm _ => rcases hn' with rfl | rfl <;> cases hz
    | gpr r2 => cases r2 with
      | SP => rcases hn' with rfl | rfl <;> cases hz
      | reg ry =>
        have hca : ca = va := hpa; subst hca
        have hz' : (ca == 0#n ||
            (ca != ~~~0#n && armIsValidLogicalImm .W32 (ca.setWidth 64))) = true := by
          rcases hn' with rfl | rfl <;> exact hz
        rw [armBinOpScrIns_and816_imm_reg hn' ca ry d hz'] at hc
        rw [BitVec.and_comm]
        exact armBinOpScr_and816_regImm_wp hn' ry d ca vb hd hscr hpb.2 hz' hc

private theorem lshr816_mask_mod {n : Nat} (hn' : n = 8 ∨ n = 16) (x : BitVec 32) (vb : BitVec n)
    (hx : x.setWidth n = vb) :
    (x &&& BitVec.ofNat 32 (n - 1)).toNat % 32 = vb.toNat % n := by
  have hrbn : x.toNat % 2 ^ n = vb.toNat := by
    have := congrArg BitVec.toNat hx; simpa only [BitVec.toNat_setWidth] using this
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, ← hrbn]
  rcases hn' with rfl | rfl
  · rw [show (8 - 1) % 2 ^ 32 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 3 < 32)),
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 8)]
  · rw [show (16 - 1) % 2 ^ 32 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 4 < 32)),
      Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 16)]

private theorem lshr816_zext64 {n : Nat} (hnw32 : n ≤ 32) (va : BitVec n) (amt : Nat) :
    (va.setWidth 32 >>> amt).setWidth 64 = (va >>> amt).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases hadd : amt + i < n
  · have h1 : amt + i < 32 := Nat.lt_of_lt_of_le hadd hnw32
    simp only [h1, decide_true, Bool.true_and]
  · have h0 : va.getLsbD (amt + i) = false := BitVec.getLsbD_of_ge va _ (Nat.le_of_not_lt hadd)
    simp only [h0, Bool.and_false]

private theorem armLshr816_varFb_wp [Host] {n : Nat} (hn' : n = 8 ∨ n = 16)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {ca cb : List Instr} {ra rb : XReg} {s : MachineData}
    (ha : armArgInIns .X16 pa = some (ca, ra)) (hb : armArgInIns .X17 pb = some (cb, rb))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean (ca ++ cb ++ [armExt32I false n .X16 ra] ++
        [armIselInsI (.AND_i (.low (.reg .X17) .W32) (zr rb .W32) (armShiftMaskConst n))] ++
        [armIselInsI (.LSRV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))])) (fun s' =>
      AbiGprHolds (armMach.getGpr s' (.reg d)) (.bits n) (va >>> (vb.toNat % n)) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s := by
  have ⟨hn64, hnw32, hn0⟩ : n ≤ 64 ∧ n ≤ 32 ∧ 0 < n := by rcases hn' with rfl | rfl <;> decide
  simp only [List.append_assoc, emitClean_append, emitClean_cons, emitClean_nil]
  rw [← List.append_assoc (emitClean ca) (emitClean cb), ← emitClean_append]
  refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
  rintro s₂ ⟨hra, hrb, _, hneB, hd₂, hst₂, hfr₂⟩
  refine armWp_cons (armExt32_wp false hn0 hnw32 .X16 ra s₂ va hra) ?_
  rintro s₃ hs₃
  have hrb3 : (s₃.regs.getXReg rb).toBitVec.setWidth n = vb := by
    rw [hs₃, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneB.symm]; exact hrb
  have hfr₃ := armFrame_scratch_trans hfr₂ (hs₃ ▸ frame_wr .X16 _ x16_mem_scratch maskNone)
  refine armWp_cons (armDirFallsTo_wp (Q := fun s' =>
      s' = wr s₃ .X17 (((s₃.regs.getXReg rb).toBitVec.setWidth 32 &&&
        BitVec.ofNat 32 (n - 1)).setWidth 64))
    fun {_} _ _ _ _ hk => by
      rcases hn' with rfl | rfl <;>
        (simp only [armShiftMaskConst, t_step_simp, RegWidth.bits, MemWidth.bits];
         exact hk _ (by simp [wr]))) ?_
  rintro s₄ hs₄
  have hfr₄ := armFrame_scratch_trans hfr₃ (hs₄ ▸ frame_wr .X17 _ x17_mem_scratch maskNone)
  have h16 : (s₄.regs.getXReg .X16).toBitVec.setWidth 32 = va.setWidth 32 := by
    rw [hs₄, Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide : XReg.X17 ≠ .X16), hs₃,
      Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rfl
  have h17 : ((s₄.regs.getXReg .X17).toBitVec.setWidth 32).toNat % 32 = vb.toNat % n := by
    rw [hs₄, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    exact lshr816_mask_mod hn' _ vb (by rwa [BitVec.setWidth_setWidth_of_le _ hnw32])
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' =>
      s' = wr s₄ d ((va.setWidth 32 >>> (vb.toNat % n)).setWidth 64))
    fun {_} _ _ _ _ hk => by
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits, h16, h17]
      exact hk _ rfl) fun _ hs' => ?_
  subst hs'
  refine ⟨⟨hn64, by rw [get_wr_same, lshr816_zext64 hnw32]⟩, by rw [hs₄, hs₃]; exact hd₂,
    armFrame_status_eq (fun r hr =>
      (get_wr_of_ne s₄ d _ r fun e => hr (e ▸ List.mem_cons_self)).trans
      (hfr₄.1 r fun hm => hr (List.mem_cons_of_mem _ hm))) (by rw [hs₄, hs₃]; exact hst₂)⟩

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
  have ⟨hn64, hnw32, hn0⟩ : n ≤ 64 ∧ n ≤ 32 ∧ 0 < n := by rcases hn' with rfl | rfl <;> decide
  cases pa with
  | vec vr => exact vr.elim
  | imm ca0 =>
    have hc' : (do
        let (ca, ra) ← armArgInIns .X16 (.imm ca0); let (cb, rb) ← armArgInIns .X17 pb
        some (ca ++ cb ++ [armExt32I false n .X16 ra] ++
          [armIselInsI (.AND_i (.low (.reg .X17) .W32) (zr rb .W32) (armShiftMaskConst n))] ++
          [armIselInsI (.LSRV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))], maskNone)) =
        some (ci, clob) := by rcases hn' with rfl | rfl <;> exact hc
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc'
    rcases hc' with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, rfl, rfl⟩
    exact armLshr816_varFb_wp hn' (.imm ca0) pb d ha hb hga hgb hpa hpb
  | gpr r1 => cases r1 with
    | SP => rcases hn' with rfl | rfl <;> cases hc
    | reg ra => cases pb with
      | vec vr => exact vr.elim
      | gpr r2 =>
        have hc' : (do
            let (ca, ra') ← armArgInIns .X16 (.gpr (.reg ra) : PArg Reg Empty ArmCond (.bits n))
            let (cb, rb') ← armArgInIns .X17 (.gpr r2 : PArg Reg Empty ArmCond (.bits n))
            some (ca ++ cb ++ [armExt32I false n .X16 ra'] ++
              [armIselInsI (.AND_i (.low (.reg .X17) .W32) (zr rb' .W32) (armShiftMaskConst n))] ++
              [armIselInsI (.LSRV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))], maskNone)) =
            some (ci, clob) := by rcases hn' with rfl | rfl <;> exact hc
        simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc'
        rcases hc' with ⟨⟨ca, ra'⟩, ha, ⟨cb, rb'⟩, hb, rfl, rfl⟩
        exact armLshr816_varFb_wp hn' (.gpr (.reg ra)) (.gpr r2) d ha hb hga hgb hpa hpb
      | imm cb =>
        have hc' : some ([armIselInsI (.UBFM (zr d .W32) (zr ra .W32)
            (cb.toNat % n) (n - 1))], maskNone) = some (ci, clob) := by
          rcases hn' with rfl | rfl <;> exact hc
        rcases Option.some.inj hc' with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
        have hcb : cb = vb := hpb; subst hcb
        have hra32 : ((s.regs.getXReg ra).toBitVec.setWidth 32).setWidth n = va := by
          rw [BitVec.setWidth_setWidth_of_le _ hnw32]; exact hpa.2
        refine armWp_mono (armDirFallsTo_wp (Q := fun s' =>
            s' = wr s d ((va >>> (cb.toNat % n)).setWidth 64))
          fun {_} _ _ _ _ hk => by
            simp only [t_step_simp]
            rw [ubfm_lshr_subword hn' _ hra32 (Nat.mod_lt _ hn0), ← setWidth64_of_zext hnw32]
            exact hk _ rfl) fun _ hs' => ?_
        subst hs'
        exact ⟨⟨hn64, get_wr_same s d _⟩, rfl, frame_wr d _ List.mem_cons_self maskNone⟩

private theorem armZextOpIns_le {m n : Nat} {pa : PArg Reg Empty ArmCond (.bits m)} {d : XReg}
    {ci : List Instr} {clob : FlagMask} (hc : armZextOpIns m n pa d = some (ci, clob)) : m ≤ n := by
  dsimp only [armZextOpIns] at hc
  cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble m n)
  · rw [hok] at hc; cases hc
  · exact Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hok).2

private theorem armTruncOpIns_le {m n : Nat} {pa : PArg Reg Empty ArmCond (.bits m)} {d : XReg}
    {ci : List Instr} {clob : FlagMask} (hc : armTruncOpIns m n pa d = some (ci, clob)) :
    n ≤ m := by
  dsimp only [armTruncOpIns] at hc
  cases hok : ([8, 16, 32, 64].contains m && [8, 16, 32, 64].contains n && Nat.ble n m)
  · rw [hok] at hc; cases hc
  · exact Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hok).2

private theorem armZeroExtOp_and_width {n : Nat} {pa pb : PArg Reg Empty ArmCond (.bits n)}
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

private theorem armZeroExtOp_bits_ne32_false {w : Nat} (hne : w ≠ 32)
    (h : (w == 32) = true) : False := by
  rw [beq_false_of_ne hne] at h; cases h

private theorem armBoolAndOr_sc_wp [Host] (isOr : Bool) (pa pb : PArg Reg Empty ArmCond .bool)
    (d : XReg) {ci : List Instr} {clob : FlagMask} {a b : Bool} {P : Tup Val [.bool] → Prop}
    {s : MachineData}
    (hz : armZeroExtOp (if isOr then .or .bool else .and .bool) (pa, pb, ()) (.gpr (.reg d), ()) =
      true)
    (hc : armBoolAndOrIns isOr pa pb d = some (ci, clob))
    (hpa : armMach.PArgHolds s .bool pa a) (hpb : armMach.PArgHolds s .bool pb b)
    (hP : P (if isOr then (a || b, ()) else (a && b, ()))) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      (∃ rv : Bool, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) .bool rv) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  by_cases hnog : armHasNoGprArg (sig := [.bool, .bool]) (pa, pb, ()) = true
  · obtain ⟨hna, hnb⟩ := noGpr_pair hnog
    exact armBoolAndOr_abi_wp isOr pa pb d hna hnb hc hpa hpb hP
  · have hsc : pa = .imm isOr ∨ pb = .imm isOr := by
      cases isOr <;> cases pa with
      | vec v => exact v.elim
      | imm ca => cases ca <;> (try exact Or.inl rfl) <;> cases pb with
        | vec v => exact v.elim | flag _ => exact absurd rfl hnog | gpr _ => cases hz
        | imm cb => cases cb <;> first | exact Or.inr rfl | exact absurd rfl hnog
      | flag _ => cases pb with
        | vec v => exact v.elim | flag _ => exact absurd rfl hnog | gpr _ => cases hz
        | imm cb => cases cb <;> first | exact Or.inr rfl | exact absurd rfl hnog
      | gpr _ => cases pb with
        | vec v => exact v.elim | flag _ | gpr _ => cases hz
        | imm cb => cases cb <;> first | exact Or.inr rfl | cases hz
    have hres : (if isOr then a || b else a && b) = isOr := by
      rcases hsc with rfl | rfl
      · have ha : isOr = a := hpa; rw [← ha]; cases isOr <;> rfl
      · have hb : isOr = b := hpb; rw [← hb]; cases isOr <;> simp
    have hcMov : armMovImmI d (BitVec.ofNat 64 isOr.toNat) = ci ∧ maskNone = clob := by
      rcases hsc with rfl | rfl
      · cases pb with
        | vec v => exact v.elim | imm _ | flag _ => exact absurd rfl hnog
        | gpr r => cases r with | SP => cases hc | reg _ =>
          cases isOr <;> exact Prod.mk.inj (Option.some.inj hc)
      · cases pa with
        | vec v => exact v.elim | imm _ | flag _ => exact absurd rfl hnog
        | gpr r => cases r with | SP => cases hc | reg _ =>
          cases isOr <;> exact Prod.mk.inj (Option.some.inj hc)
    rcases hcMov with ⟨rfl, rfl⟩
    exact armBoolImm_abi_wp d isOr (by cases isOr <;> exact hres ▸ hP)

private theorem armCmpOpIns_to_scr {o : CmpOp} {w : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits w)} {d : XReg} {ci : List Instr} {clob : FlagMask}
    (hc : armCmpOpIns o w pa pb (.gpr (.reg d)) = some (ci, clob)) :
    ∃ scrOut, armCmpOpScrIns [] o w pa pb (.gpr (.reg d)) = some (ci, clob, scrOut) := by
  have hmap := armCmpOpScrIns_nil_fst o w pa pb (.gpr (.reg d))
  rw [hc] at hmap
  cases h0 : armCmpOpScrIns [] o w pa pb (.gpr (.reg d))
  · rw [h0] at hmap; cases hmap
  · rename_i t'; rcases t' with ⟨c', cl', scrOut⟩; rw [h0] at hmap
    rcases Prod.mk.inj (Option.some.inj hmap) with ⟨rfl, rfl⟩; exact ⟨scrOut, rfl⟩

private theorem armFrame_single_to_scr {d : XReg} {clob : FlagMask} {s s' : MachineData}
    (hfr : armMach.Frame armCondReads s s' [.reg d] [] clob) :
    armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob :=
  hfr.weaken (fun _ hm => by cases List.mem_singleton.mp hm; exact List.mem_cons_self)
    (fun v => v.elim) (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])

private theorem armZeroExtOp_non32_cases {sig : List Ty} {t0 : Ty} {code : OpCode sig [t0]}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {d : XReg}
    (hne32 : t0 ≠ .bits 32) (hz : armZeroExtOp code pas (.gpr (.reg d), ()) = true)
    {Goal : {sig : List Ty} → {t0 : Ty} → OpCode sig [t0] →
      Tup (PArg Reg Empty ArmCond) sig → Prop}
    (hZext : ∀ m n pa, Goal (.zext m n) (pa, ()))
    (hOfBool : ∀ n pa, Goal (.ofBool n) (pa, ()))
    (hCmp : ∀ o w pa pb, Goal (.cmp o (.bits w) .bool rfl) (pa, pb, ()))
    (hNotBool : ∀ pa, armHasNoGprArg (sig := [.bool]) (pa, ()) = true → Goal (.not .bool) (pa, ()))
    (hXorBool : ∀ pa pb, armHasNoGprArg (sig := [.bool, .bool]) (pa, pb, ()) = true →
      Goal (.xor .bool) (pa, pb, ()))
    (hCopyBool : ∀ pa,
      armHasNoGprArg (sig := [.bool]) (pa, ()) = true → Goal (.copy .bool) (pa, ()))
    (hCopy816 : ∀ w (cv : BitVec w), w = 8 ∨ w = 16 → Goal (.copy (.bits w)) (.imm cv, ()))
    (hAndBool : ∀ pa pb, armZeroExtOp (.and .bool) (pa, pb, ()) (.gpr (.reg d), ()) = true →
      Goal (.and .bool) (pa, pb, ()))
    (hAnd816 : ∀ w pa pb, w = 8 ∨ w = 16 →
      armZeroExtOp (.and (.bits w)) (pa, pb, ()) (.gpr (.reg d), ()) = true →
      Goal (.and (.bits w)) (pa, pb, ()))
    (hOrBool : ∀ pa pb, armZeroExtOp (.or .bool) (pa, pb, ()) (.gpr (.reg d), ()) = true →
      Goal (.or .bool) (pa, pb, ()))
    (hTrunc : ∀ m w pa, w = 8 ∨ w = 16 → armHasNoGprArg (sig := [.bits m]) (pa, ()) = true →
      Goal (.trunc m w) (pa, ()))
    (hLshr : ∀ w pa pb, w = 8 ∨ w = 16 → Goal (.lshr (.bits w)) (pa, pb, ())) :
    Goal code pas := by
  cases code with
  | zext m n => rcases pas with ⟨pa, ⟨⟩⟩; exact hZext m n pa
  | ofBool n => rcases pas with ⟨pa, ⟨⟩⟩; exact hOfBool n pa
  | cmp o t m hm =>
    subst hm; cases t with
    | bits w => rcases pas with ⟨pa, pb, ⟨⟩⟩; exact hCmp o w pa pb
    | _ => cases hz
  | not _ => cases t0 with
    | bool => rcases pas with ⟨pa, ⟨⟩⟩; exact hNotBool pa hz
    | bits w => exact False.elim (armZeroExtOp_bits_ne32_false (fun e => hne32 (e ▸ rfl)) hz)
    | _ => cases hz
  | xor _ => cases t0 with
    | bool => rcases pas with ⟨pa, pb, ⟨⟩⟩; exact hXorBool pa pb hz
    | bits w => exact False.elim (armZeroExtOp_bits_ne32_false (fun e => hne32 (e ▸ rfl)) hz)
    | _ => cases hz
  | copy _ => cases t0 with
    | bool => rcases pas with ⟨pa, ⟨⟩⟩; exact hCopyBool pa hz
    | bits w =>
      have hne : (w == 32) = false := beq_false_of_ne fun e => hne32 (e ▸ rfl)
      rcases pas with ⟨pa, ⟨⟩⟩
      change (w == 32 || ((w == 8 || w == 16) && armHasNoGprArg (sig := [.bits w]) (pa, ()))) = true
        at hz
      rw [hne] at hz
      simp only [Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with ⟨hw816, hnog⟩
      cases pa with
      | vec v => exact v.elim | gpr _ => cases hnog | imm cv => exact hCopy816 w cv hw816
    | _ => cases hz
  | «and» _ => cases t0 with
    | bool => rcases pas with ⟨pa, pb, ⟨⟩⟩; exact hAndBool pa pb hz
    | bits w =>
      rcases pas with ⟨pa, pb, ⟨⟩⟩
      exact hAnd816 w pa pb (armZeroExtOp_and_width hz fun e => hne32 (e ▸ rfl)) hz
    | _ => cases hz
  | «or» _ => cases t0 with
    | bool => rcases pas with ⟨pa, pb, ⟨⟩⟩; exact hOrBool pa pb hz
    | bits w => exact False.elim (armZeroExtOp_bits_ne32_false (fun e => hne32 (e ▸ rfl)) hz)
    | _ => cases hz
  | trunc m w =>
    have hne : (w == 32) = false := beq_false_of_ne fun e => hne32 (e ▸ rfl)
    rcases pas with ⟨pa, ⟨⟩⟩
    change (w == 32 || ((w == 8 || w == 16) && armHasNoGprArg (sig := [.bits m]) (pa, ()))) = true
      at hz
    rw [hne] at hz
    simp only [Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
    exact hTrunc m w pa hz.1 hz.2
  | lshr _ =>
    cases t0 with
    | bits w =>
      have hw816 : w = 8 ∨ w = 16 := by
        have hne : (w == 32) = false := beq_false_of_ne fun e => hne32 (e ▸ rfl)
        change [8, 16, 32].contains w = true at hz
        simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · cases hne
      rcases pas with ⟨pa, pb, ⟨⟩⟩; exact hLshr w pa pb hw816
    | bool | float _ | pair _ _ => cases hz
  | _ =>
    refine False.elim ?_
    try cases t0
    all_goals
      first
      | exact armZeroExtOp_bits_ne32_false (fun e => hne32 (e ▸ rfl)) hz
      | cases hz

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
  | SP => cases hz
  | reg d =>
    obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
    have hd1 : ∀ r ∈ @tupDstGprs Reg Empty ArmCond [.bool] (.gpr (.reg d), ()), r ∉ armScratch := by
      simpa [tupDstGprs] using hrd
    revert hargs hrel hwp hc
    refine armZeroExtOp_non32_cases hne32 hz
      (Goal := fun {sig t0} code pas => ∀ (vs : Tup Val sig) (P : Tup Val [t0] → Prop),
        (∀ r ∈ tupArgGprs pas, r ∉ armScratch) →
        TRel (armMach.PArgHolds s) pas vs → code.wp vs P →
        armOpIns code pas (.gpr (.reg d), ()) vh = some (ci, clob) →
        armMach.FallsTo armCondReads h k (emitClean ci) (.reg d :: armScratch) [] clob s
          (fun s' => (∃ rv : Val t0, P (rv, ()) ∧ AbiGprHolds (armMach.getGpr s' (.reg d)) t0 rv) ∧
            armMach.mem s' = armMach.mem s) post)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ vs P
    · intro m n pa vs P _ hrel hwp hc; rcases vs with ⟨va, ⟨⟩⟩
      exact armFallsTo_of_wp (armWp_mono
        (armZextOp_scr_wp pa d hrd hc (trel1_inv hrel) (armZextOpIns_le hc) (scrOk_nil s))
        fun _ ⟨_, ha, hm, hfr, _⟩ => ⟨⟨⟨va.setWidth n, hwp, ha⟩, hm⟩, armFrame_single_to_scr hfr⟩)
    · intro n pa vs P _ hrel hwp hc; rcases vs with ⟨b, ⟨⟩⟩
      exact armFallsTo_of_wp (armWp_mono
        (armOfBoolOp_scr_wp pa d hrd hc (trel1_inv hrel) (scrOk_nil s))
        fun _ ⟨_, ha, hm, hfr, _⟩ => ⟨⟨⟨BitVec.ofNat n b.toNat, hwp, ha⟩, hm⟩,
          armFrame_single_to_scr hfr⟩)
    · intro o w pa pb vs P hargs hrel hwp hc; rcases vs with ⟨va, vb, ⟨⟩⟩
      obtain ⟨scrOut, hscr⟩ := armCmpOpIns_to_scr hc
      have ⟨hpa, hpb⟩ := trel2_inv hrel
      have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
        hargs r (by rw [tupArgGprs_cons, List.mem_append]; exact Or.inl hr)
      have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
        hargs r (by rw [tupArgGprs_cons, List.mem_append, tupArgGprs_cons, List.mem_append]
                    exact Or.inr (Or.inl hr))
      exact armFallsTo_of_wp (armWp_mono
        (armCmpOpScr_wp o pa pb (.gpr (.reg d)) hscr hga hgb hd1 (scrOk_nil s) hpa hpb)
        fun _ ⟨_, habi, _, hm, hfr, _⟩ => ⟨⟨⟨o.evalBits va vb, hwp, habi (.reg d) rfl⟩, hm⟩, hfr⟩)
    · intro pa hnog vs P _ hrel hwp hc
      exact armFallsTo_of_wp (armWp_mono (armBoolNoGpr_abi_wp (.not .bool) (pa, ()) d hnog hc hrel
        hwp) fun _ ⟨hp, hm, hfr⟩ => ⟨⟨hp, hm⟩, hfr⟩)
    · intro pa pb hnog vs P _ hrel hwp hc
      exact armFallsTo_of_wp (armWp_mono (armBoolNoGpr_abi_wp (.xor .bool) (pa, pb, ()) d hnog hc
        hrel hwp) fun _ ⟨hp, hm, hfr⟩ => ⟨⟨hp, hm⟩, hfr⟩)
    · intro pa hnog vs P _ hrel hwp hc
      exact armFallsTo_of_wp (armWp_mono (armBoolNoGpr_abi_wp (.copy .bool) (pa, ()) d hnog hc hrel
        hwp) fun _ ⟨hp, hm, hfr⟩ => ⟨⟨hp, hm⟩, hfr⟩)
    · intro w cv hw816 vs P _ hrel hwp hc; rcases vs with ⟨va, ⟨⟩⟩
      have hcv : cv = va := trel1_inv hrel; subst hcv
      have hw64 : w ≤ 64 := by rcases hw816 with rfl | rfl <;> decide
      have hc' : some (armMovImmI d (cv.setWidth 64), maskNone) = some (ci, clob) := by
        rcases hw816 with rfl | rfl <;> exact hc
      rcases Option.some.inj hc' with ⟨rfl, rfl⟩
      exact armFallsTo_of_wp (armWp_mono (armMovImm_wp d (cv.setWidth 64) s) fun _ hs' => by
        subst hs'; exact ⟨⟨⟨cv, hwp, ⟨hw64, get_wr_same s d _⟩⟩, rfl⟩,
          frame_wr d _ List.mem_cons_self maskNone⟩)
    · intro pa pb hza vs P _ hrel hwp hc; rcases vs with ⟨a, b, ⟨⟩⟩
      obtain ⟨hpa, hpb⟩ := trel2_inv hrel
      exact armFallsTo_of_wp (armWp_mono (armBoolAndOr_sc_wp false pa pb d hza hc hpa hpb hwp)
        fun _ ⟨hp, hm, hfr⟩ => ⟨⟨hp, hm⟩, hfr⟩)
    · intro w pa pb hw816 hza vs P _ hrel hwp hc; rcases vs with ⟨va, vb, ⟨⟩⟩
      change (armBinOpFlagsScrIns [] .and w pa pb d vh).map (fun (c, cl, _) => (c, cl)) =
        some (ci, clob) at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨⟨ci', cl', scrOut⟩, hci', hceq⟩
      rcases Prod.mk.inj hceq with ⟨rfl, rfl⟩
      have hci'' : armBinOpScrIns [] .and w pa pb d = some (ci', cl', scrOut) := by
        rcases hw816 with rfl | rfl <;> exact hci'
      obtain ⟨hpa, hpb⟩ := trel2_inv hrel
      exact armFallsTo_of_wp (armWp_mono
        (armBinOpScr_and816_abi_wp hw816 pa pb d hza hci'' hrd (scrOk_nil s) hpa hpb)
        fun _ ⟨habi, hm, hfr, _⟩ => ⟨⟨⟨va &&& vb, hwp, habi⟩, hm⟩, hfr⟩)
    · intro pa pb hzo vs P _ hrel hwp hc; rcases vs with ⟨a, b, ⟨⟩⟩
      obtain ⟨hpa, hpb⟩ := trel2_inv hrel
      exact armFallsTo_of_wp (armWp_mono (armBoolAndOr_sc_wp true pa pb d hzo hc hpa hpb hwp)
        fun _ ⟨hp, hm, hfr⟩ => ⟨⟨hp, hm⟩, hfr⟩)
    · intro m w pa hw816 hnog vs P _ hrel hwp hc; rcases vs with ⟨va, ⟨⟩⟩
      have hw64 : w ≤ 64 := by rcases hw816 with rfl | rfl <;> decide
      exact armFallsTo_of_wp (armWp_mono
        (armTruncOp_scr_wp pa d hrd hc (trel1_inv hrel) (armTruncOpIns_le hc) (scrOk_nil s))
        fun _ ⟨_, habi, hm, hfr, _⟩ => ⟨⟨⟨va.setWidth w, hwp, ⟨hw64, habi (Or.inr hnog)⟩⟩, hm⟩,
          armFrame_single_to_scr hfr⟩)
    · intro w pa pb hw816 vs P hargs hrel hwp hc; rcases vs with ⟨va, vb, ⟨⟩⟩
      obtain ⟨hpa, hpb⟩ := trel2_inv hrel
      have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
        hargs r (by rw [tupArgGprs_cons, List.mem_append]; exact Or.inl hr)
      have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
        hargs r (by rw [tupArgGprs_cons, List.mem_append, tupArgGprs_cons, List.mem_append]
                    exact Or.inr (Or.inl hr))
      exact armFallsTo_of_wp (armWp_mono (armLshr816_abi_wp hw816 pa pb d hc hga hgb hpa hpb)
        fun _ ⟨habi, hm, hfr⟩ => ⟨⟨⟨va >>> (vb.toNat % w), hwp, habi⟩, hm⟩, hfr⟩)


end LeanQbe.T.Arm64
