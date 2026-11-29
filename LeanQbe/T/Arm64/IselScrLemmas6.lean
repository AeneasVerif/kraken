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

/-! ## 3. Scratch-Address Sign-Extending Load & Memory-Compare Specs (`Wave-B`) -/

private theorem getGpr_setSp_ne_reg {regs : Reg64s} {v : UInt64} {x : XReg} :
    ({ regs with SP := v } : Reg64s).getXReg x = regs.getXReg x := by
  cases x <;> rfl

theorem armLoadSextAddrScr_noLab {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {m n : Nat} {rd : Reg} {a : AddrArg Reg} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    (hc : armLoadSextAddrScr scr sa m n rd a = some (c, clob, scrOut, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  dsimp only [armLoadSextAddrScr] at hc
  split at hc; · simp at hc
  cases hsc : armMemScale (.bits m) <;> rw [hsc] at hc
  · simp at hc
  · dsimp only [bind, Option.bind_some] at hc
    split at hc
    · simp at hc
    · obtain ⟨⟨_, _⟩, _, rfl, _, _⟩ := Option.bind_eq_some_iff.mp hc
      exact emitClean_noLab _ l

theorem armLoadSextZextIdxAddrScr_noLab {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {m n : Nat} {rd base idx : Reg} {sc : AddrScale} {disp : Int64} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    (hc : armLoadSextZextIdxAddrScr scr sa m n rd base idx sc disp =
      some (c, clob, scrOut, saOut)) (l : Sym) : Kraken.Directive.label l ∉ c := by
  dsimp only [armLoadSextZextIdxAddrScr] at hc
  split at hc; · simp at hc
  cases hsc : armMemScale (.bits m) <;> rw [hsc] at hc
  · simp at hc
  · dsimp only [bind, Option.bind_some] at hc
    obtain ⟨_, _, hc'⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨⟨_, _⟩, _, rfl, _, _⟩ := Option.bind_eq_some_iff.mp hc'
    exact emitClean_noLab _ l

theorem armCmpMemAddrScr_noLab {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {co : CmpOp} {w : Nat} {a : AddrArg Reg} {pb : PArg Reg Empty ArmCond (.bits w)}
    {pd : PDst Reg Empty ArmCond .bool} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    (hc : armCmpMemAddrScr scr sa co w a pb pd = some (c, clob, scrOut, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  dsimp only [armCmpMemAddrScr] at hc
  split at hc; · simp at hc
  cases hsc : armMemScale (.bits w) <;> rw [hsc] at hc
  · simp at hc
  · dsimp only [bind, Option.bind_some] at hc
    split at hc
    · simp at hc
    · obtain ⟨⟨_, _⟩, _, rfl, _, _⟩ := Option.bind_eq_some_iff.mp hc
      exact emitClean_noLab _ l

theorem armCmpMemZextIdxAddrScr_noLab {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {co : CmpOp} {w : Nat} {rb ri : Reg} {sc : AddrScale} {disp : Int64}
    {pb : PArg Reg Empty ArmCond (.bits w)} {pd : PDst Reg Empty ArmCond .bool}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {saOut : Option (ScrAddr Reg)}
    (hc : armCmpMemZextIdxAddrScr scr sa co w rb ri sc disp pb pd =
      some (c, clob, scrOut, saOut)) (l : Sym) : Kraken.Directive.label l ∉ c := by
  dsimp only [armCmpMemZextIdxAddrScr] at hc
  split at hc; · simp at hc
  cases hsc : armMemScale (.bits w) <;> rw [hsc] at hc
  · simp at hc
  · dsimp only [bind, Option.bind_some] at hc
    obtain ⟨_, _, hc'⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨⟨_, _⟩, _, rfl, _, _⟩ := Option.bind_eq_some_iff.mp hc'
    exact emitClean_noLab _ l

theorem armLoadSextAddrScr_spec {fn h k scr sa m n rd a c clob scrOut saOut v s post}
    (hf : armGpr.loadSextAddrScr? = some fn)
    (hc_in : fn scr sa m n rd a = some (c, clob, scrOut, saOut))
    (hrd : rd ∉ armScratch) (haregs : ∀ r ∈ a.regs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hv : loadVal (armMach.mem s) (.bits m) (a.eval (get s)) = some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => armMach.getGpr s' rd = v.signExtend 64 ∧ armMach.mem s' = armMach.mem s ∧
        ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h; cases hf
  dsimp only [armGpr, armLoadSextAddrScr] at hc_in
  split at hc_in; · simp at hc_in
  cases hsc : armMemScale (.bits m) with
  | none => simp [hsc] at hc_in
  | some scale =>
    simp only [hsc, bind, Option.bind_some] at hc_in
    have hva : armAddrValid scale a = true := by
      cases h' : armAddrValid scale a <;> simp_all
    rw [show (!armAddrValid scale a) = false by simp [hva]] at hc_in
    simp only [Bool.false_eq_true, ↓reduceIte] at hc_in
    have hsetup := armSetupAddrScr2_wp scr sa scale a s haregs hva hscr hsa
    generalize armSetupAddrScr2 scr sa scale a = res at hc_in hsetup
    rcases res with ⟨setup, addr, scr1, sa1⟩
    rcases hsetup with ⟨hnoSp, hwpSetup⟩
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc_in
    rcases hc_in with ⟨⟨ci, cl⟩, htail, rfl, rfl, hpair⟩
    cases rd with
    | SP =>
      rcases hpair with ⟨rfl, rfl⟩
      simp only [armLoadSextTailIns, bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at htail
      rcases htail with ⟨dir, hdir, rfl, rfl⟩
      simp only [emitClean_append, emitClean_cons, emitClean_nil]
      refine armFallsTo_of_wp (armWp_append hwpSetup ?_)
      rintro s₁ ⟨heval, hx₁, _, hdmem₁, hst₁, _, hscr₁, _⟩
      refine armWp_cons
        (armLoadSextDir_wp hdir hnoSp heval (by simpa [armMach, hdmem₁] using hv)) ?_
      rintro s₂ rfl
      refine armWp_mono (armMovToSp_wp .X16 (wr s₁ .X16 (v.signExtend 64))) ?_
      rintro s₃ rfl
      have hkill : ScrOk armMach armScratch (armKillScr [.reg .X16] scr1)
          { regs := { (wr s₁ .X16 (v.signExtend 64)).regs with
              SP := UInt64.ofBitVec (get (wr s₁ .X16 (v.signExtend 64)) (.reg .X16)) },
            status := (wr s₁ .X16 (v.signExtend 64)).status,
            dmem := (wr s₁ .X16 (v.signExtend 64)).dmem } := by
        refine scrOk_kill_of_keeps hscr₁ fun r hr hne16 => ?_
        cases r with
        | SP => exact absurd (show XRegOrSp.SP ∈ armScratch from hr) (by simp [armScratch])
        | reg xr =>
          have hx16 : xr ≠ .X16 := fun e => hne16 (e ▸ by simp)
          change (({ (wr s₁ .X16 _).regs with SP := _ } : Reg64s).getXReg xr).toBitVec =
            (s₁.regs.getXReg xr).toBitVec
          rw [getGpr_setSp_ne_reg, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx16.symm]
      refine ⟨⟨by simp [get_sp, get_wr_same], hdmem₁, hkill,
          by simp [killScrAddr, ScrAddrOk]⟩, armFrame_status_eq ?_ hst₁⟩
      intro r hr
      simp only [List.mem_cons, armScratch, List.not_mem_nil, or_false, not_or] at hr
      cases r with
      | SP => exact absurd rfl hr.1
      | reg xr =>
        have hx16 : xr ≠ .X16 := fun e => hr.2.1 (congrArg XRegOrSp.reg e)
        simp only [get_reg, getGpr_setSp_ne_reg, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx16.symm]
        exact congrArg UInt64.toBitVec (hx₁ xr hx16)
    | reg d =>
      rcases hpair with ⟨rfl, rfl⟩
      simp only [armLoadSextTailIns, bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at htail
      rcases htail with ⟨dir, hdir, rfl, rfl⟩
      simp only [emitClean_append, emitClean_cons, emitClean_nil]
      refine armFallsTo_of_wp (armWp_append hwpSetup ?_)
      rintro s₁ ⟨heval, _, _, hdmem₁, hst₁, hfr₁, hscr₁, hsa₁⟩
      refine armWp_mono
        (armLoadSextDir_wp hdir hnoSp heval (by simpa [armMach, hdmem₁] using hv)) ?_
      rintro s₂ rfl
      have hd16 : (.reg .X16 : Reg) ≠ .reg d := fun e => hrd (e ▸ x16_mem_scratch)
      refine ⟨⟨by simp [get_wr_same], hdmem₁, scrOk_wr_nonScr hscr₁ hrd,
          scrAddrOk_kill_reg hrd hsa₁ (get_wr_of_ne s₁ d _ (.reg .X16) hd16)
            (fun r _ hne => get_wr_of_ne s₁ d _ r hne)⟩,
        armFrame_status_eq ?_ hst₁⟩
      intro r hr
      have hnd : r ≠ .reg d := fun e => hr (e ▸ List.mem_cons_self)
      rw [get_wr_of_ne s₁ d _ r hnd]
      exact hfr₁.1 r fun h16 =>
        hr (by simp at h16; subst h16; exact List.mem_cons_of_mem _ x16_mem_scratch)

theorem armLoadSextZextIdxAddrScr_spec
    {fn h k scr sa m n rd base idx sc disp c clob scrOut saOut v vb vi s post}
    (hf : armGpr.loadSextZextIdxAddrScr? = some fn)
    (hc_in : fn scr sa m n rd base idx sc disp = some (c, clob, scrOut, saOut))
    (hrd : rd ∉ armScratch) (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hv : loadVal (armMach.mem s) (.bits m) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) =
      some v) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => armMach.getGpr s' rd = v.signExtend 64 ∧ armMach.mem s' = armMach.mem s ∧
        ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr [rd] saOut) s') post := by
  letI := h; cases hf
  dsimp only [armGpr, armLoadSextZextIdxAddrScr] at hc_in
  split at hc_in; · simp at hc_in
  cases hsc : armMemScale (.bits m) with
  | none => simp [hsc] at hc_in
  | some scale =>
    simp only [hsc, bind, Option.bind_some, Option.bind_eq_some_iff] at hc_in
    rcases hc_in with ⟨⟨setup, addr, scr1, sa1⟩, hsa2, hc2⟩
    rcases base with rb | _ <;> rcases idx with ri | _ <;>
      (try dsimp only [armSetupAddrZextScr2] at hsa2) <;> try simp at hsa2
    rcases hsa2 with ⟨hva, hsa2⟩
    · have hrb : (s.regs.getXReg rb).toBitVec = vb := by
        simpa [GprHolds, armMach, get_reg] using hvb.2
      have hri : (s.regs.getXReg ri).toBitVec.setWidth 32 = vi := by
        simpa [GprHolds, armMach, get_reg] using hvi.2
      have hsetup := armSetupIdxDispAddrScr_wp scr sa true scale rb ri sc disp s hbase hidx hva
        hscr hsa
      rw [hsa2, hrb, hri] at hsetup
      rcases hsetup with ⟨hnoSp, hwpSetup⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hc2
      rcases hc2 with ⟨⟨ci, cl⟩, htail, rfl, rfl, hpair⟩
      cases rd with
      | SP =>
        rcases hpair with ⟨rfl, rfl⟩
        simp only [armLoadSextTailIns, bind, Option.bind_eq_some_iff, Option.some.injEq,
          Prod.mk.injEq] at htail
        rcases htail with ⟨dir, hdir, rfl, rfl⟩
        simp only [emitClean_append, emitClean_cons, emitClean_nil]
        refine armFallsTo_of_wp (armWp_append hwpSetup ?_)
        rintro s₁ ⟨heval, hx₁, _, hdmem₁, hst₁, _, hscr₁, _⟩
        refine armWp_cons (armLoadSextDir_wp hdir hnoSp heval (by simpa [armMach, hdmem₁] using hv))
          ?_
        rintro s₂ rfl
        refine armWp_mono (armMovToSp_wp .X16 (wr s₁ .X16 (v.signExtend 64))) ?_
        rintro s₃ rfl
        have hkill : ScrOk armMach armScratch (armKillScr [.reg .X16] scr1)
            { regs := { (wr s₁ .X16 (v.signExtend 64)).regs with
                SP := UInt64.ofBitVec (get (wr s₁ .X16 (v.signExtend 64)) (.reg .X16)) },
              status := (wr s₁ .X16 (v.signExtend 64)).status,
              dmem := (wr s₁ .X16 (v.signExtend 64)).dmem } := by
          refine scrOk_kill_of_keeps hscr₁ fun r hr hne16 => ?_
          cases r with
          | SP => exact absurd (show XRegOrSp.SP ∈ armScratch from hr) (by simp [armScratch])
          | reg xr =>
            have hx16 : xr ≠ .X16 := fun e => hne16 (e ▸ by simp)
            change (({ (wr s₁ .X16 _).regs with SP := _ } : Reg64s).getXReg xr).toBitVec =
              (s₁.regs.getXReg xr).toBitVec
            rw [getGpr_setSp_ne_reg, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx16.symm]
        refine ⟨⟨by simp [get_sp, get_wr_same], hdmem₁, hkill,
            by simp [killScrAddr, ScrAddrOk]⟩, armFrame_status_eq ?_ hst₁⟩
        intro r hr
        simp only [List.mem_cons, armScratch, List.not_mem_nil, or_false, not_or] at hr
        cases r with
        | SP => exact absurd rfl hr.1
        | reg xr =>
          have hx16 : xr ≠ .X16 := fun e => hr.2.1 (congrArg XRegOrSp.reg e)
          simp only [get_reg, getGpr_setSp_ne_reg, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx16.symm]
          exact congrArg UInt64.toBitVec (hx₁ xr hx16)
      | reg d =>
        rcases hpair with ⟨rfl, rfl⟩
        simp only [armLoadSextTailIns, bind, Option.bind_eq_some_iff, Option.some.injEq,
          Prod.mk.injEq] at htail
        rcases htail with ⟨dir, hdir, rfl, rfl⟩
        simp only [emitClean_append, emitClean_cons, emitClean_nil]
        refine armFallsTo_of_wp (armWp_append hwpSetup ?_)
        rintro s₁ ⟨heval, _, _, hdmem₁, hst₁, hfr₁, hscr₁, hsa₁⟩
        refine armWp_mono (armLoadSextDir_wp hdir hnoSp heval (by simpa [armMach, hdmem₁] using hv))
          ?_
        rintro s₂ rfl
        have hd16 : (.reg .X16 : Reg) ≠ .reg d := fun e => hrd (e ▸ x16_mem_scratch)
        refine ⟨⟨by simp [get_wr_same], hdmem₁, scrOk_wr_nonScr hscr₁ hrd,
            scrAddrOk_kill_reg hrd hsa₁ (get_wr_of_ne s₁ d _ (.reg .X16) hd16)
              (fun r _ hne => get_wr_of_ne s₁ d _ r hne)⟩,
          armFrame_status_eq ?_ hst₁⟩
        intro r hr
        have hnd : r ≠ .reg d := fun e => hr (e ▸ List.mem_cons_self)
        rw [get_wr_of_ne s₁ d _ r hnd]
        exact hfr₁.1 r fun h16 =>
          hr (by simp at h16; subst h16; exact List.mem_cons_of_mem _ x16_mem_scratch)

private theorem armCmpSeqFinish_prepend {setup cmpCode : List Instr} {cond : ArmCond}
    {dst : PDst Reg Empty ArmCond .bool} {ci : List Instr} {clob : FlagMask}
    (h : armCmpSeqFinish (setup ++ cmpCode) cond dst = some (ci, clob)) :
    ∃ ci0, armCmpSeqFinish cmpCode cond dst = some (ci0, clob) ∧ ci = setup ++ ci0 := by
  cases dst with
  | vec v => exact v.elim
  | flag c =>
    dsimp only [armCmpSeqFinish] at h
    by_cases hcc : (c == cond) = true
    · simp only [hcc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨cmpCode, by simp [armCmpSeqFinish, hcc], rfl⟩
    · simp [hcc] at h
  | gpr r => cases r with
    | SP => simp [armCmpSeqFinish] at h
    | reg d =>
      dsimp only [armCmpSeqFinish] at h
      rcases Option.some.inj h with ⟨rfl, rfl⟩
      exact ⟨cmpCode ++ [armCset64I d cond], rfl, by simp [List.append_assoc]⟩

private theorem armCmpMemTail_prepend {o : CmpOp} {n : Nat} {setup : List Instr}
    {addr : AddrExpr} {pb : PArg Reg Empty ArmCond (.bits n)}
    {dst : PDst Reg Empty ArmCond .bool} {ci : List Instr} {clob : FlagMask}
    (hc : armCmpMemTailIns o n setup addr pb dst = some (ci, clob)) :
    ∃ ci0, armCmpMemTailIns o n [] addr pb dst = some (ci0, clob) ∧ ci = setup ++ ci0 := by
  have hif : ∀ {α β} (b : Bool) (x y : Option α) (f : α → Option β),
      (if b = true then x.bind f else y.bind f) = (if b = true then x else y).bind f := by
    intro α β b x y f; cases b <;> rfl
  dsimp only [armCmpMemTailIns] at hc ⊢
  simp only [bind] at hc ⊢; rw [hif] at hc ⊢
  rcases Option.bind_eq_some_iff.mp hc with ⟨ldDir, hldDir, hc'⟩
  by_cases hsw : armCmpMemSwapped o dst = true
  · simp only [hsw, ↓reduceIte] at hc' ⊢
    rcases Option.bind_eq_some_iff.mp hc' with ⟨sq, hsq, hfin⟩
    rw [List.append_assoc] at hfin
    obtain ⟨ci0, hfin0, rfl⟩ := armCmpSeqFinish_prepend hfin
    exact ⟨ci0, Option.bind_eq_some_iff.mpr ⟨ldDir, hldDir,
      Option.bind_eq_some_iff.mpr ⟨sq, hsq, hfin0⟩⟩, rfl⟩
  · have hswF : armCmpMemSwapped o dst = false := Bool.eq_false_iff.mpr hsw
    simp only [hswF, Bool.false_eq_true, ↓reduceIte] at hc' ⊢
    have bind_pre : ∀ {m : Option (List Instr)},
        (m.bind fun cmpSeq => armCmpSeqFinish (setup ++ [ldDir] ++ cmpSeq) (armCmpCond o) dst) =
          some (ci, clob) →
        ∃ ci0, (m.bind fun cmpSeq =>
          armCmpSeqFinish ([] ++ [ldDir] ++ cmpSeq) (armCmpCond o) dst) = some (ci0, clob) ∧
          ci = setup ++ ci0 := by
      intro m hm
      rcases Option.bind_eq_some_iff.mp hm with ⟨cmpSeq, hcmp, hfin⟩
      rw [List.append_assoc] at hfin
      obtain ⟨ci0, hfin0, rfl⟩ := armCmpSeqFinish_prepend hfin
      exact ⟨ci0, Option.bind_eq_some_iff.mpr ⟨cmpSeq, hcmp, hfin0⟩, rfl⟩
    cases pb with
    | vec v => exact v.elim
    | gpr r => cases r with
      | SP => simp at hc'
      | reg _ =>
        by_cases hw8 : (n == 8 || n == 16) = true
        · simp only [hw8, ↓reduceIte] at hldDir hc' ⊢
          obtain ⟨ci0, h0, rfl⟩ := bind_pre hc'
          exact ⟨ci0, Option.bind_eq_some_iff.mpr ⟨ldDir, hldDir, h0⟩, rfl⟩
        · have hw8F : (n == 8 || n == 16) = false := Bool.eq_false_iff.mpr hw8
          simp only [hw8F, Bool.false_eq_true, ↓reduceIte] at hldDir hc' ⊢
          obtain ⟨ci0, h0, rfl⟩ := bind_pre hc'
          exact ⟨ci0, Option.bind_eq_some_iff.mpr ⟨ldDir, hldDir, h0⟩, rfl⟩
    | imm _ =>
      by_cases hw8 : (n == 8 || n == 16) = true
      · simp only [hw8, ↓reduceIte] at hldDir hc' ⊢
        cases himm : armCmpImmIns? .W32 .X17
            (if armIsSignedCmp o = true then _ else _) <;>
        · simp only [himm] at hc' ⊢
          obtain ⟨ci0, h0, rfl⟩ := bind_pre hc'
          exact ⟨ci0, Option.bind_eq_some_iff.mpr ⟨ldDir, hldDir, h0⟩, rfl⟩
      · have hw8F : (n == 8 || n == 16) = false := Bool.eq_false_iff.mpr hw8
        simp only [hw8F, Bool.false_eq_true, ↓reduceIte] at hldDir hc' ⊢
        cases himm : armCmpImmIns? (armWidthOf n) .X17 _ <;>
        · simp only [himm] at hc' ⊢
          obtain ⟨ci0, h0, rfl⟩ := bind_pre hc'
          exact ⟨ci0, Option.bind_eq_some_iff.mpr ⟨ldDir, hldDir, h0⟩, rfl⟩

private theorem armCmpMemFlagsOut_of_noWidth {o : CmpOp} {w : Nat}
    {pb : PArg Reg Empty ArmCond (.bits w)} {pd : PDst Reg Empty ArmCond .bool} {lf : Bool}
    (hw : [8, 16, 32, 64].contains w = true) (hsp : pb ≠ .gpr .SP)
    (hfl : armGpr.cmpMemFlagsOut? o pd = some lf) : armCmpMemFlagsOut o w pb pd = some lf := by
  dsimp only [armGpr, armCmpMemFlagsOut?] at hfl
  dsimp only [armCmpMemFlagsOut]
  split at hfl; · cases hfl
  rename_i hsgn; have hsgnT : armIsSignedCmp o = true := not_not_eq_true hsgn
  simp only [hw, ↓reduceIte, Bool.false_eq_true, hsgnT, Bool.not_true, Bool.and_false]
  cases pd with
  | vec v => exact v.elim
  | gpr r => cases r with
    | SP => cases hfl
    | reg _ => cases pb with
      | vec v => exact v.elim
      | imm _ => exact hfl
      | gpr r' => cases r' with | SP => exact absurd rfl hsp | reg _ => exact hfl
  | flag cf =>
    dsimp only at hfl ⊢
    by_cases hcf : (cf == armCmpCond o) = true
    · simp only [hcf, ↓reduceIte] at hfl ⊢
      cases pb with
      | vec v => exact v.elim
      | imm _ => exact hfl
      | gpr r' => cases r' with | SP => exact absurd rfl hsp | reg _ => exact hfl
    · simp [hcf] at hfl

private theorem armCmpMem_pb_ne_sp {o : CmpOp} {n : Nat} {setup : List Instr} {addr : AddrExpr}
    {pb : PArg Reg Empty ArmCond (.bits n)} {pd : PDst Reg Empty ArmCond .bool}
    {ci : List Instr} {cl : FlagMask} (hc : armCmpMemTailIns o n setup addr pb pd = some (ci, cl)) :
    pb ≠ .gpr .SP := by
  intro h; subst h; dsimp only [armCmpMemTailIns] at hc
  split at hc <;>
    (rcases Option.bind_eq_some_iff.mp hc with ⟨_, _, hc'⟩;
     split at hc' <;> simp [armCmpMemSwapSeq] at hc')

private theorem armCmpMemTail_addrScr_finish [Host] {o : CmpOp} {w : Nat}
    {setup : List Instr} {addr : AddrExpr} {effAddr : BitVec 64}
    {pb : PArg Reg Empty ArmCond (.bits w)} {pd : PDst Reg Empty ArmCond .bool}
    {ci0 : List Instr} {cl : FlagMask} {va vb : BitVec w}
    {scr1 : List (Reg × BitVec 64)} {sa1 : Option (ScrAddr Reg)} {s : MachineData}
    (hw : [8, 16, 32, 64].contains w = true)
    (hnoSp : ∃ rx, addr.base = .low (.reg rx) .W64)
    (hwpSetup : _root_.Program.wp (emitClean setup) (fun s₁ =>
      (∀ [Labels] p, addr.eval s₁ p = (effAddr, s₁)) ∧
      (∀ x, x ≠ .X16 → s₁.regs.getXReg x = s.regs.getXReg x) ∧
      s₁.regs.SP = s.regs.SP ∧ s₁.dmem = s.dmem ∧ s₁.status = s.status ∧
      armMach.Frame armCondReads s s₁ [.reg .X16] [] maskNone ∧
      ScrOk armMach armScratch scr1 s₁ ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) sa1 s₁) (fun _ _ => False) s)
    (htail0 : armCmpMemTailIns o w [] addr pb pd = some (ci0, cl))
    (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch) (hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hload : loadVal (armMach.mem s) (.bits w) effAddr = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb) :
    let keep16 := armCmpMemKeepX16 o w pb pd
    let scrOut := armKillScr (if keep16 then [.reg .X17] else [.reg .X16, .reg .X17]) scr1
    let saOut := if keep16 then sa1 else none
    _root_.Program.wp (emitClean (setup ++ ci0)) (fun s' =>
      (armMach.PDstHolds s' .bool pd (o.evalBits va vb) ∧
        (armGpr.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits va vb)) ∧
        (∀ lf, armGpr.cmpMemFlagsOut? o pd = some lf →
          FlagCmpOk armMach armGpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr pd.gprs saOut) s') ∧
      armMach.Frame armCondReads s s' (pd.gprs ++ armScratch) [] cl) (fun _ _ => False) s := by
  have hn : w ∈ [8, 16, 32, 64] := List.contains_iff_mem.mp hw
  have hsp : pb ≠ .gpr .SP := armCmpMem_pb_ne_sp htail0
  rw [emitClean_append]
  refine armWp_append hwpSetup ?_
  rintro s₁ ⟨heval, hx₁, hsp₁, hdmem₁, hst₁, hfr₁, hscr₁, hsa₁⟩
  have hpb₁ : armMach.PArgHolds s₁ (.bits w) pb vb := by
    cases pb with
    | imm _ => exact hpb
    | vec vr => exact vr.elim
    | gpr r =>
      have hr : r ≠ .reg .X16 := fun e => hgb r (by simp) (e ▸ x16_mem_scratch)
      have hgeq : get s₁ r = get s r := by
        cases r with
        | SP => exact congrArg UInt64.toBitVec hsp₁
        | reg x => exact congrArg UInt64.toBitVec (hx₁ x fun e => hr (congrArg XRegOrSp.reg e))
      rw [Machine.PArgHolds] at hpb ⊢; dsimp only [armMach, GprHolds] at hpb ⊢; rw [hgeq]; exact hpb
  have hwp0 : _root_.Program.wp (emitClean ([] : List Instr)) (fun s' =>
      (∀ [Labels] p, addr.eval s' p = (effAddr, s')) ∧
      (∀ x, x ≠ .X16 → s'.regs.getXReg x = s₁.regs.getXReg x) ∧
      s'.regs.SP = s₁.regs.SP ∧ s'.dmem = s₁.dmem ∧ s'.status = s₁.status ∧
      armMach.Frame armCondReads s₁ s' [.reg .X16] [] maskNone ∧
      (armCmpMemKeepX16 o w pb pd = true → s'.regs.getXReg .X16 = s₁.regs.getXReg .X16))
      (fun _ _ => False) s₁ :=
    armWp_nil ⟨heval, fun _ _ => rfl, rfl, rfl, rfl,
      Machine.Frame.refl (M := armMach) armCondReads s₁ [.reg .X16] [] maskNone, fun _ => rfl⟩
  refine armWp_mono (armCmpMemTail_wp (keep16 := armCmpMemKeepX16 o w pb pd) hn hnoSp hwp0
    (fun hk => ⟨hd, hk⟩) htail0 hgb (by simpa [armMach, hdmem₁] using hload) hpb₁) ?_
  rintro s' ⟨hpd, habi, hfc, hdm', hfr', h16'⟩
  have hfr : armMach.Frame armCondReads s s' (pd.gprs ++ armScratch) [] cl :=
    ⟨fun r hr => (hfr'.1 r hr).trans (hfr₁.1 r fun h16 => hr (List.mem_append_right _ (by
        simp only [List.mem_singleton] at h16; rw [h16]; exact x16_mem_scratch))),
     fun v => v.elim,
     fun cnd hdis => by
       rw [hfr'.2.2 cnd hdis]
       dsimp only [armMach, Machine.evalCond]; rw [hst₁]⟩
  refine ⟨⟨hpd, fun _ rd hrd => habi rd hrd,
    fun lf hfl => hfc (armCmpMemFlagsOut_of_noWidth hw hsp hfl), hdm'.trans hdmem₁, ?_, ?_⟩, hfr⟩
  · by_cases hk : armCmpMemKeepX16 o w pb pd = true
    · simp only [hk, ↓reduceIte]
      refine scrOk_kill_of_keeps hscr₁ fun r hr hne17 => ?_
      have hx16 : r = .reg .X16 := by
        simp only [armScratch, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl; rfl; exact absurd List.mem_cons_self hne17
      subst hx16; exact congrArg UInt64.toBitVec (h16' hk)
    · have hkF : armCmpMemKeepX16 o w pb pd = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      refine scrOk_kill_of_keeps hscr₁ fun r hr hne => ?_
      simp only [armScratch, List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
      rcases hr with rfl | rfl; exact absurd rfl hne.1; exact absurd rfl hne.2
  · by_cases hk : armCmpMemKeepX16 o w pb pd = true
    · simp only [hk, ↓reduceIte]
      cases pd with
      | vec vr => exact vr.elim
      | flag _ =>
        rw [show PDst.gprs (.flag _) = [] from rfl,
          show killScrAddr ([] : List Reg) sa1 = sa1 by
            cases sa1 with | none => rfl | some a => cases a <;> rfl]
        exact scrAddrOk_of_keeps hsa₁ (congrArg UInt64.toBitVec (h16' hk)) fun r hr =>
          hfr'.1 r (by simp [hr])
      | gpr rd =>
        exact scrAddrOk_kill_reg (hd rd (by simp [PDst.gprs])) hsa₁
          (congrArg UInt64.toBitVec (h16' hk)) fun r hr hnr =>
          hfr'.1 r (by simp [PDst.gprs, hr, hnr])
    · have hkF : armCmpMemKeepX16 o w pb pd = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      rw [show killScrAddr pd.gprs none = none from rfl]; trivial

theorem armCmpMemAddrScr_spec
    {fn h k scr sa co w a pb pd c clob scrOut saOut va vb s post}
    (hf : armGpr.cmpMemAddrScr? = some fn)
    (hc_in : fn scr sa co w a pb pd = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ armScratch) (hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hload : loadVal (armMach.mem s) (.bits w) (a.eval (armMach.getGpr s)) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb) :
    armMach.FallsTo armGpr.condReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        (armGpr.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (armMach.getGpr s' rd) .bool (co.evalBits va vb)) ∧
        (∀ lf, armGpr.cmpMemFlagsOut? co pd = some lf →
          FlagCmpOk armMach armGpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr pd.gprs saOut) s') post := by
  letI := h; cases hf
  have haregs : ∀ r ∈ a.regs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_left _ hr)
  have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_right _ hr)
  dsimp only [armGpr, armCmpMemAddrScr] at hc_in
  split at hc_in; · simp at hc_in
  rename_i hn'
  have hw : [8, 16, 32, 64].contains w = true := not_not_eq_true hn'
  cases hsc : armMemScale (.bits w) with
  | none => simp [hsc] at hc_in
  | some scale =>
    simp only [hsc, bind, Option.bind_some] at hc_in
    have hva : armAddrValid scale a = true := by
      cases h' : armAddrValid scale a <;> simp_all
    rw [show (!armAddrValid scale a) = false by simp [hva]] at hc_in
    simp only [Bool.false_eq_true, ↓reduceIte] at hc_in
    have hsetup := armSetupAddrScr2_wp scr sa scale a s haregs hva hscr hsa
    generalize armSetupAddrScr2 scr sa scale a = res at hc_in hsetup
    rcases res with ⟨setup, addr, scr1, sa1⟩
    rcases hsetup with ⟨hnoSp, hwpSetup⟩
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc_in
    rcases hc_in with ⟨⟨ci, cl⟩, htail, rfl, rfl, rfl, rfl⟩
    obtain ⟨ci0, htail0, rfl⟩ := armCmpMemTail_prepend htail
    exact armFallsTo_of_wp (armCmpMemTail_addrScr_finish hw hnoSp hwpSetup htail0 hgb hd hload hpb)

theorem armCmpMemZextIdxAddrScr_spec
    {fn h k scr sa co w rb ri sc disp pb pd c clob scrOut saOut va vb vi vb_arg s post}
    (hf : armGpr.cmpMemZextIdxAddrScr? = some fn)
    (hc_in : fn scr sa co w rb ri sc disp pb pd = some (c, clob, scrOut, saOut))
    (hrb : rb ∉ armScratch) (hri : ri ∉ armScratch)
    (hargs : ∀ r ∈ pb.gprs, r ∉ armScratch) (hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch armGpr.scrAddrReg? sa s)
    (hvb : GprHolds (armMach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s ri) (.bits 32) vi)
    (hload : loadVal (armMach.mem s) (.bits w)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb_arg) :
    armMach.FallsTo armGpr.condReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (co.evalBits va vb_arg) ∧
        (armGpr.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (armMach.getGpr s' rd) .bool (co.evalBits va vb_arg)) ∧
        (∀ lf, armGpr.cmpMemFlagsOut? co pd = some lf →
          FlagCmpOk armMach armGpr s' (if lf then va else vb_arg) (if lf then vb_arg else va)
            false) ∧
        armMach.mem s' = armMach.mem s ∧ ScrOk armMach armScratch scrOut s' ∧
        ScrAddrOk armMach armScratch armGpr.scrAddrReg? (killScrAddr pd.gprs saOut) s') post := by
  letI := h; cases hf
  dsimp only [armGpr, armCmpMemZextIdxAddrScr] at hc_in
  split at hc_in; · simp at hc_in
  rename_i hn'
  have hw : [8, 16, 32, 64].contains w = true := not_not_eq_true hn'
  cases hsc : armMemScale (.bits w) with
  | none => simp [hsc] at hc_in
  | some scale =>
    simp only [hsc, bind, Option.bind_some, Option.bind_eq_some_iff] at hc_in
    rcases hc_in with ⟨⟨setup, addr, scr1, sa1⟩, hsa2, hc2⟩
    rcases rb with rbx | _ <;> rcases ri with rix | _ <;>
      (try dsimp only [armSetupAddrZextScr2] at hsa2) <;> try simp at hsa2
    rcases hsa2 with ⟨hva, hsa2⟩
    · have hrb_eq : (s.regs.getXReg rbx).toBitVec = vb := by
        simpa [GprHolds, armMach, get_reg] using hvb.2
      have hri_eq : (s.regs.getXReg rix).toBitVec.setWidth 32 = vi := by
        simpa [GprHolds, armMach, get_reg] using hvi.2
      have hsetup := armSetupIdxDispAddrScr_wp scr sa true scale rbx rix sc disp s hrb hri hva
        hscr hsa
      rw [hsa2, hrb_eq, hri_eq] at hsetup
      rcases hsetup with ⟨hnoSp, hwpSetup⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hc2
      rcases hc2 with ⟨⟨ci, cl⟩, htail, rfl, rfl, rfl, rfl⟩
      obtain ⟨ci0, htail0, rfl⟩ := armCmpMemTail_prepend htail
      exact armFallsTo_of_wp
        (armCmpMemTail_addrScr_finish hw hnoSp hwpSetup htail0 hargs hd hload hpb)

end LeanQbe.T.Arm64
