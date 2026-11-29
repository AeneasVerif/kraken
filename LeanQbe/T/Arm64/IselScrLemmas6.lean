module

public import LeanQbe.T.Arm64.IselScrLemmas5

/-!
# AArch64 Wave 6.2-A `armLeaArithScr` & `armLeaArithZextScr` Proofs — Part 6

Verifies `FallsTo` soundness and label-freedom for `armLeaArithScr` and `armLeaArithZextScr`
(`OPT-3b` `.X16` `ScrAddr` cache reuse and invalidation).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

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
  split at hc
  · cases hc
  · cases rd with | SP => simp at hc | reg d => cases idx with | SP => simp at hc | reg ri =>
    simp only [bind, Option.bind_some] at hc
    cases base? with
    | some rb => cases rb with | SP => simp at hc | reg rbx =>
      dsimp only at hc; split at hc
      · obtain ⟨rfl, _, _⟩ := Option.some.inj hc; exact emitClean_noLab _ l
      · obtain ⟨_, _, hc'⟩ := Option.bind_eq_some_iff.mp hc
        split at hc'
        · split at hc' <;> (obtain ⟨rfl, _, _⟩ := Option.some.inj hc'; exact emitClean_noLab _ l)
        · obtain ⟨rfl, _, _⟩ := Option.some.inj hc'; exact emitClean_noLab _ l
    | none =>
      dsimp only at hc; split at hc <;> split at hc
      · obtain ⟨rfl, _, _⟩ := Option.some.inj hc; exact emitClean_noLab _ l
      · obtain ⟨_, _, hc'⟩ := Option.bind_eq_some_iff.mp hc
        obtain ⟨rfl, _, _⟩ := Option.some.inj hc'; exact emitClean_noLab _ l
      · obtain ⟨rfl, _, _⟩ := Option.some.inj hc; exact emitClean_noLab _ l
      · obtain ⟨_, _, hc'⟩ := Option.bind_eq_some_iff.mp hc
        obtain ⟨rfl, _, _⟩ := Option.some.inj hc'; exact emitClean_noLab _ l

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
  cases rd with | SP => simp at hc | reg d => cases idx with | SP => simp at hc | reg ri =>
    simp only [bind, Option.bind_some] at hc
    cases base? with
    | none =>
      dsimp only at hc; split at hc
      · cases hc
      · split at hc
        · obtain ⟨rfl, _, _⟩ := Option.some.inj hc; exact emitClean_noLab _ l
        · obtain ⟨_, _, hc'⟩ := Option.bind_eq_some_iff.mp hc
          obtain ⟨rfl, _, _⟩ := Option.some.inj hc'; exact emitClean_noLab _ l
    | some rb => cases rb with | SP => simp at hc | reg rbx =>
      obtain ⟨amt, _, hc'⟩ := Option.bind_eq_some_iff.mp hc
      split at hc'
      · obtain ⟨rfl, _, _⟩ := Option.some.inj hc'; exact emitClean_noLab _ l
      · obtain ⟨_, _, hc''⟩ := Option.bind_eq_some_iff.mp hc'
        cases hsc : AddrScale.ofShift? shift <;> rw [hsc] at hc'' <;> dsimp only at hc''
        · obtain ⟨rfl, _, _⟩ := Option.some.inj hc''; exact emitClean_noLab _ l
        · split at hc'' <;> (obtain ⟨rfl, _, _⟩ := Option.some.inj hc''; exact emitClean_noLab _ l)

end LeanQbe.T.Arm64
