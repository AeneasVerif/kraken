module

public import LeanQbe.T.Arm64.IselLemmas2
public import LeanQbe.T.Arm64.IselCorePure

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 3.0a

Weakest-precondition correctness for `armDivRemOp`, `bswap`, `clz`/`cls`/`rbit`/`ctz`, and
`armCmpOp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-! ## 1. Arithmetic, bitfield, status-frame, and instruction WP helpers -/

@[expose, reducible]
def armDivEval (k : ArmDivK) {n : Nat} (a b : BitVec n) : BitVec n :=
  match k with
  | .udiv => if b == 0 then 0 else a / b
  | .sdiv => if b == 0 then 0 else a.sdiv b
  | .urem => a % b
  | .srem => a.srem b

private theorem sdivDefined_ne_zero {n : Nat} {a b : BitVec n}
    (h : sdivDefined a b = true) : b ≠ 0 := by
  simp only [sdivDefined, Bool.and_eq_true, bne_iff_ne] at h; exact h.1

private theorem setWidth32_ne_zero {n : Nat} (hn : n ≤ 32) {x : BitVec n} (hx : x ≠ 0) :
    x.setWidth 32 ≠ 0#32 := fun h => hx (by
  have := congrArg (BitVec.setWidth n) h
  rwa [BitVec.setWidth_setWidth_of_le _ hn, BitVec.setWidth_eq, BitVec.setWidth_zero] at this)

private theorem signExtend32_ne_zero {n : Nat} (hn : n ≤ 32) {x : BitVec n} (hx : x ≠ 0) :
    x.signExtend 32 ≠ 0#32 := fun h => hx (by
  have := congrArg (BitVec.setWidth n) h
  rwa [setWidth_signExtend_self hn, BitVec.setWidth_zero] at this)

theorem armStatusScratch_after [Host] {c : List Directive} {s s₂ : MachineData}
    {st : StatusFlags}
    (hwp : _root_.Program.wp c (fun s' => s' = { s₂ with status := st }) (fun _ _ => False) s₂)
    (hd₂ : s₂.dmem = s.dmem) (hfr₂ : armMach.Frame armCondReads s s₂ armScratch [] maskNone) :
    _root_.Program.wp c (fun s' =>
      s'.regs = s₂.regs ∧ s'.status = st ∧ s'.dmem = s.dmem ∧
      armMach.Frame armCondReads s s' armScratch [] maskNZCV) (fun _ _ => False) s₂ :=
  armWp_mono hwp fun s' hs' => by
    subst hs'; refine ⟨rfl, rfl, hd₂, armFrame_nzcv fun r hr => by simpa [get] using hfr₂.1 r hr⟩

private theorem armDivDir_wp [Host] (isSigned : Bool) (w : RegWidth) (t ra rb : XReg)
    (s : MachineData) :
    _root_.Program.wp
      [if isSigned then ins (.SDIV (zr t w) (zr ra w) (zr rb w))
       else ins (.UDIV (zr t w) (zr ra w) (zr rb w))]
      (fun s' => s' = wr s t (BitVec.setWidth 64
        (let a := (s.regs.getXReg ra).toBitVec.setWidth w.bits
         let b := (s.regs.getXReg rb).toBitVec.setWidth w.bits
         if b == 0 then 0#w.bits else if isSigned then a.sdiv b else a / b)))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases isSigned <;> cases w <;>
      (simp only [t_step_simp, Bool.false_eq_true, ↓reduceIte]
       exact hk _ (by simp [RegWidth.bits, MemWidth.bits]))

private theorem armMsubDir_wp [Host] (w : RegWidth) (d t rb ra : XReg) (s : MachineData) :
    _root_.Program.wp [ins (.MSUB (zr d w) (zr t w) (zr rb w) (zr ra w))]
      (fun s' => s' = wr s d (BitVec.setWidth 64
        ((s.regs.getXReg ra).toBitVec.setWidth w.bits -
         (s.regs.getXReg t).toBitVec.setWidth w.bits *
             (s.regs.getXReg rb).toBitVec.setWidth w.bits)))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases w <;> (simp only [t_step_simp]; exact hk _ (by simp [RegWidth.bits, MemWidth.bits]))

theorem armCselDir_wp [Host] (w : RegWidth) (d a b : XReg) (cond : CondCode) (s : MachineData) :
    _root_.Program.wp [ins (.CSEL (zr d w) (zr a w) (zr b w) cond)]
      (fun s' => s' = wr s d ((if cond.interp s.status
        then (s.regs.getXReg a).toBitVec.setWidth w.bits
        else (s.regs.getXReg b).toBitVec.setWidth w.bits).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases w <;> (simp only [t_step_simp]; exact hk _ (by simp [RegWidth.bits, MemWidth.bits]))

private theorem getLsbD_bswapGo {w : Nat} (x : BitVec w) :
    ∀ k i, i < 8 * k → 8 * k ≤ w →
      (bswapBits.go x k).getLsbD i = x.getLsbD (8 * (k - 1 - i / 8) + i % 8)
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi, hkw => by
    simp only [bswapBits.go, BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h8 : i < 8
    · simp only [h8, ↓reduceIte, Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8, Nat.add_sub_cancel,
        Nat.sub_zero, decide_true, Bool.true_and]
    · have hle : 8 ≤ i := Nat.le_of_not_lt h8
      have hi' : i - 8 < 8 * k :=
        Nat.sub_lt_left_of_lt_add hle (by rwa [Nat.mul_succ, Nat.add_comm] at hi)
      have hkw' : 8 * k ≤ w := Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_succ k)) hkw
      simp only [h8, ↓reduceIte]
      rw [getLsbD_bswapGo x k (i - 8) hi' hkw']
      have hdiv : i / 8 = (i - 8) / 8 + 1 := by
        rw [← Nat.add_div_right _ (by decide : 0 < 8), Nat.sub_add_cancel hle]
      have hmod : (i - 8) % 8 = i % 8 := by
        rw [← Nat.add_mod_right (i - 8) 8, Nat.sub_add_cancel hle]
      rw [hdiv, hmod, Nat.add_sub_cancel, Nat.sub_add_eq, Nat.sub_right_comm]

private theorem getLsbD_bswap {w : Nat} (hdvd : w = 16 ∨ w = 32 ∨ w = 64) (x : BitVec w)
    {i : Nat} (hi : i < w) :
    (bswapBits x).getLsbD i = x.getLsbD (8 * (w / 8 - 1 - i / 8) + i % 8) := by
  rcases hdvd with rfl | rfl | rfl <;>
    (simp only [bswapBits, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
     exact getLsbD_bswapGo x _ i hi (by decide))

private theorem bswap_stage_getLsbD {w s : Nat} (v mLo mHi : BitVec w) {j : Nat} (hj : j < w)
    (hs : 0 < s)
    (hLo : ∀ i : Fin w, mLo.getLsbD i.1 = decide ((i.1 / s) % 2 = 0))
    (hHi : ∀ i : Fin w, mHi.getLsbD i.1 = decide ((i.1 / s) % 2 = 1))
    (hEven : ∀ i : Fin w, (i.1 / s) % 2 = 0 → s + i.1 < w) :
    (((v &&& mLo) <<< s) ||| ((v &&& mHi) >>> s)).getLsbD j =
      v.getLsbD (if (j / s) % 2 = 0 then j + s else j - s) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and, hj, decide_true, Bool.true_and]
  have haddDiv : (s + j) / s = j / s + 1 := by rw [Nat.add_comm, Nat.add_div_right _ hs]
  by_cases he : (j / s) % 2 = 0
  · have hlt : s + j < w := hEven ⟨j, hj⟩ he
    have hhi : mHi.getLsbD (s + j) = true := by
      rw [hHi ⟨s + j, hlt⟩, haddDiv, Nat.add_mod, he]; rfl
    have hleft : (!decide (j < s) && (v.getLsbD (j - s) && mLo.getLsbD (j - s))) = false := by
      by_cases hjs : j < s
      · simp [hjs]
      · have hle : s ≤ j := Nat.le_of_not_lt hjs
        have hlt' : j - s < w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj
        have hdiv : (j - s) / s + 1 = j / s := by
          rw [← Nat.add_div_right _ hs, Nat.sub_add_cancel hle]
        have hlo : mLo.getLsbD (j - s) = false := by
          rw [hLo ⟨j - s, hlt'⟩, decide_eq_false_iff_not]
          intro h0
          have : (j / s) % 2 = 1 := by rw [← hdiv, Nat.add_mod, h0]
          rw [he] at this; exact nomatch this
        simp [hlo]
    rw [hleft, hhi, ite_eq_left_iff.mpr fun h => absurd he h, Bool.false_or, Bool.and_true,
      Nat.add_comm]
  · have hpos : 0 < j / s := Nat.pos_of_ne_zero fun h0 => he (by rw [h0])
    have hle : s ≤ j := Nat.le_of_not_lt fun hlt => Nat.ne_of_gt hpos (Nat.div_eq_of_lt hlt)
    have hlt' : j - s < w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj
    have hdiv : (j - s) / s + 1 = j / s := by
      rw [← Nat.add_div_right _ hs, Nat.sub_add_cancel hle]
    have hodd : (j / s) % 2 = 1 :=
      (Nat.mod_two_eq_zero_or_one (j / s)).resolve_left he
    have hlo : mLo.getLsbD (j - s) = true := by
      rw [hLo ⟨j - s, hlt'⟩, decide_eq_true_iff]
      rcases Nat.mod_two_eq_zero_or_one ((j - s) / s) with h0 | h1
      · exact h0
      · exfalso; have : (j / s) % 2 = 0 := by rw [← hdiv, Nat.add_mod, h1]
        exact he this
    have hright : (v.getLsbD (s + j) && mHi.getLsbD (s + j)) = false := by
      by_cases hsj : s + j < w
      · have hhi : mHi.getLsbD (s + j) = false := by
          rw [hHi ⟨s + j, hsj⟩, haddDiv, Nat.add_mod, hodd]; rfl
        simp [hhi]
      · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hsj)]; rfl
    rw [decide_eq_false (Nat.not_lt_of_ge hle), Bool.not_false, Bool.true_and,
      hlo, hright, ite_eq_right_iff.mpr fun h => absurd h he, Bool.and_true, Bool.or_false]

private theorem bswap_rev16_32 (x : BitVec 32) :
    ((((x &&& 0x00FF00FF00FF00FF#32) <<< 8) |||
      ((x &&& 0xFF00FF00FF00FF00#32) >>> 8)).setWidth 16) =
      bswapBits (x.setWidth 16) := by
  change (((x &&& 0x00FF00FF#32) <<< 8 ||| (x &&& 0xFF00FF00#32) >>> 8).setWidth 16) = _
  have hidx : ∀ i : Fin 16,
      (if (i.1 / 8) % 2 = 0 then i.1 + 8 else i.1 - 8) =
        8 * (16 / 8 - 1 - i.1 / 8) + i.1 % 8 := by decide
  have hlt16 : ∀ i : Fin 16,
      8 * (16 / 8 - 1 - i.1 / 8) + i.1 % 8 < 16 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth,
    bswap_stage_getLsbD x _ _ (Nat.lt_trans hi (by decide)) (by decide) (by decide) (by decide)
      (by decide),
    getLsbD_bswap (Or.inl rfl) _ hi, BitVec.getLsbD_setWidth,
    decide_eq_true hi, Bool.true_and, hidx ⟨i, hi⟩, decide_eq_true (hlt16 ⟨i, hi⟩), Bool.true_and]

private theorem bswap_rev_32 (x : BitVec 32) :
    let step1 := ((x &&& 0x00FF00FF#32) <<< 8) ||| ((x &&& 0xFF00FF00#32) >>> 8)
    (((step1 &&& 0x0000FFFF#32) <<< 16) ||| ((step1 &&& 0xFFFF0000#32) >>> 16)) = bswapBits x := by
  dsimp only
  have h2 : ∀ i : Fin 32, (if (i.1 / 16) % 2 = 0 then i.1 + 16 else i.1 - 16) < 32 := by decide
  have hidx : ∀ i : Fin 32,
      let j := if (i.1 / 16) % 2 = 0 then i.1 + 16 else i.1 - 16
      (if (j / 8) % 2 = 0 then j + 8 else j - 8) =
        8 * (32 / 8 - 1 - i.1 / 8) + i.1 % 8 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bswap_stage_getLsbD _ _ _ hi (by decide) (by decide) (by decide) (by decide),
    bswap_stage_getLsbD _ _ _ (h2 ⟨i, hi⟩) (by decide) (by decide) (by decide) (by decide),
    getLsbD_bswap (Or.inr (Or.inl rfl)) _ hi, hidx ⟨i, hi⟩]

private theorem bswap_rev_64 (x : BitVec 64) :
    let step1 := ((x &&& 0x00FF00FF00FF00FF#64) <<< 8) ||| ((x &&& 0xFF00FF00FF00FF00#64) >>> 8)
    let step2 :=
      ((step1 &&& 0x0000FFFF0000FFFF#64) <<< 16) ||| ((step1 &&& 0xFFFF0000FFFF0000#64) >>> 16)
    (((step2 &&& 0x00000000FFFFFFFF#64) <<< 32) |||
      ((step2 &&& 0xFFFFFFFF00000000#64) >>> 32)) = bswapBits x := by
  dsimp only
  have h3 : ∀ i : Fin 64, (if (i.1 / 32) % 2 = 0 then i.1 + 32 else i.1 - 32) < 64 := by decide
  have h2 : ∀ i : Fin 64,
      let j := if (i.1 / 32) % 2 = 0 then i.1 + 32 else i.1 - 32
      (if (j / 16) % 2 = 0 then j + 16 else j - 16) < 64 := by decide
  have hidx : ∀ i : Fin 64,
      let j := if (i.1 / 32) % 2 = 0 then i.1 + 32 else i.1 - 32
      let k := if (j / 16) % 2 = 0 then j + 16 else j - 16
      (if (k / 8) % 2 = 0 then k + 8 else k - 8) =
        8 * (64 / 8 - 1 - i.1 / 8) + i.1 % 8 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [bswap_stage_getLsbD _ _ _ hi (by decide) (by decide) (by decide) (by decide),
    bswap_stage_getLsbD _ _ _ (h3 ⟨i, hi⟩) (by decide) (by decide) (by decide) (by decide),
    bswap_stage_getLsbD _ _ _ (h2 ⟨i, hi⟩) (by decide) (by decide) (by decide) (by decide),
    getLsbD_bswap (Or.inr (Or.inr rfl)) _ hi, hidx ⟨i, hi⟩]


/-! ## 2. Part 3 `armOp` WP theorems (`div/rem`, `bswap`, `clz/cls/rbit/ctz`, `cmp`, `select`) -/

private theorem divDir_mul_eq {w : Nat} (isSigned : Bool) (a b : BitVec w) :
    (if b == 0 then 0#w else if isSigned then a.sdiv b else a / b) * b =
      (if isSigned then a.sdiv b else a / b) * b := by
  by_cases hb : b = 0#w <;> simp [hb]

private theorem armDiv_rem_tmp_spec {n : Nat} {pa pb : PArg Reg Empty ArmCond (.bits n)}
    {ca cb : List Instr} {ra rb : XReg}
    (ha : armArgInIns .X16 pa = some (ca, ra)) (hb : armArgInIns .X17 pb = some (cb, rb))
    (hnotii : ∀ ca' cb', pa = .imm ca' → pb = .imm cb' → False)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch) :
    let t : XReg := match (generalizing := false) pb with | .gpr _ => .X17 | .imm _ => .X16
    XRegOrSp.reg t ∈ armScratch ∧ t ≠ ra ∧ t ≠ rb := by
  cases pb with
  | vec vr => exact vr.elim
  | gpr r => cases r with
    | SP => simp [armArgInIns, armArgInScr] at hb
    | reg xb =>
      simp only [armArgInIns, armArgInScr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩
      have hxb := (xreg_ne_scratch_of_not_mem (hgb (.reg xb) (by simp [PArg.gprs]))).2
      have hra17 : ra ≠ .X17 := by
        cases pa with
        | vec vr => exact vr.elim
        | imm _ =>
          simp only [armArgInIns, armArgInScr, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, rfl⟩; decide
        | gpr r' => cases r' with | SP => simp [armArgInIns, armArgInScr] at ha | reg xa =>
          simp only [armArgInIns, armArgInScr, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, rfl⟩
          exact (xreg_ne_scratch_of_not_mem (hga (.reg xa) (by simp [PArg.gprs]))).2
      exact ⟨x17_mem_scratch, hra17.symm, hxb.symm⟩
  | imm cb' =>
    simp only [armArgInIns, armArgInScr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩
    have hra16 : ra ≠ .X16 := by
      cases pa with
      | vec vr => exact vr.elim
      | imm ca' => exact absurd rfl (hnotii ca' cb' rfl)
      | gpr r' => cases r' with | SP => simp [armArgInIns, armArgInScr] at ha | reg xa =>
        simp only [armArgInIns, armArgInScr, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at ha
        rcases ha with ⟨rfl, rfl⟩
        exact (xreg_ne_scratch_of_not_mem (hga (.reg xa) (by simp [PArg.gprs]))).1
    exact ⟨x16_mem_scratch, hra16.symm, fun h => nomatch h⟩

private theorem armDiv3264_step_wp [Host] (isSigned isRem : Bool) (w : RegWidth)
    (d t ra rb : XReg) {va vb : BitVec w.bits} {s s₂ : MachineData}
    (hra : (s₂.regs.getXReg ra).toBitVec.setWidth w.bits = va)
    (hrb : (s₂.regs.getXReg rb).toBitVec.setWidth w.bits = vb)
    (hd₂ : s₂.dmem = s.dmem) (hfr₂ : armMach.Frame armCondReads s s₂ armScratch [] maskNone)
    (ht : isRem = true → XRegOrSp.reg t ∈ armScratch ∧ t ≠ ra ∧ t ≠ rb) :
    let divD r : Instr :=
      if isSigned then armIselInsI (.SDIV (zr r w) (zr ra w) (zr rb w))
      else armIselInsI (.UDIV (zr r w) (zr ra w) (zr rb w))
    let tail : List Instr :=
      if isRem then [divD t, armIselInsI (.MSUB (zr d w) (zr t w) (zr rb w) (zr ra w))]
      else [divD d]
    let target := if isRem then (if isSigned then va.srem vb else va % vb)
                  else (if vb == 0 then 0 else if isSigned then va.sdiv vb else va / vb)
    _root_.Program.wp (emitClean tail) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) w.bits target ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s₂ := by
  intro divD tail target
  have hn64 : w.bits ≤ 64 := by cases w <;> decide
  cases isRem
  · dsimp only [tail]; simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
    rw [show [Kraken.Directive.instr (divD d)] =
        [if isSigned then ins (.SDIV (zr d w) (zr ra w) (zr rb w))
         else ins (.UDIV (zr d w) (zr ra w) (zr rb w))] by cases isSigned <;> rfl]
    refine armWrDst_after_scratch hn64 d (armDivDir_wp isSigned w d ra rb s₂) hd₂ hfr₂ ?_ ?_
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, hra, hrb]; rfl
    · intro _; rw [hra, hrb]; rfl
  · obtain ⟨htmem, htra, htrb⟩ := ht rfl
    dsimp only [tail]; simp only [↓reduceIte, emitClean_cons, emitClean_nil]
    rw [show [Kraken.Directive.instr (divD t),
          Kraken.Directive.instr (armIselInsI (.MSUB (zr d w) (zr t w) (zr rb w) (zr ra w)))] =
        [if isSigned then ins (.SDIV (zr t w) (zr ra w) (zr rb w))
         else ins (.UDIV (zr t w) (zr ra w) (zr rb w)),
         ins (.MSUB (zr d w) (zr t w) (zr rb w) (zr ra w))] by cases isSigned <;> rfl]
    refine armScratch_cons htmem hd₂ hfr₂ (armDivDir_wp isSigned w t ra rb s₂)
      fun s₃ hs₃ hd₃ hfr₃ => ?_
    have hval : (s₃.regs.getXReg ra).toBitVec.setWidth w.bits -
        (s₃.regs.getXReg t).toBitVec.setWidth w.bits *
          (s₃.regs.getXReg rb).toBitVec.setWidth w.bits =
        target := by
      rw [hs₃]; simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ htra, Reg64s.getXReg_setXReg_of_ne _ _ _ _ htrb,
        BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, hra, hrb, divDir_mul_eq, target]
      cases isSigned
      · exact (umod_eq_sub _ _).symm
      · exact (srem_eq_sub _ _).symm
    refine armWrDst_after_scratch hn64 d (armMsubDir_wp w d t rb ra s₃) hd₃ hfr₃ ?_ ?_
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, hval]
    · intro _; rw [hval]

private theorem armDiv3264_fallback_wp [Host] (isSigned isRem : Bool) {n : Nat}
    (hn' : n = 32 ∨ n = 64) (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {ca cb : List Instr} {ra rb : XReg} {s : MachineData}
    (ha : armArgInIns .X16 pa = some (ca, ra)) (hb : armArgInIns .X17 pb = some (cb, rb))
    (hnotii : ∀ ca' cb', pa = .imm ca' → pb = .imm cb' → False)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    let w := armWidthOf n
    let t : XReg := match (generalizing := false) pb with | .gpr _ => .X17 | .imm _ => .X16
    let divD r : Instr :=
      if isSigned then armIselInsI (.SDIV (zr r w) (zr ra w) (zr rb w))
      else armIselInsI (.UDIV (zr r w) (zr ra w) (zr rb w))
    let code : List Instr :=
      if isRem then ca ++ cb ++ [divD t, armIselInsI (.MSUB (zr d w) (zr t w) (zr rb w) (zr ra w))]
      else ca ++ cb ++ [divD d]
    let target := if isRem then (if isSigned then va.srem vb else va % vb)
                  else (if vb == 0 then 0 else if isSigned then va.sdiv vb else va / vb)
    _root_.Program.wp (emitClean code) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n target ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone) (fun _ _ => False) s := by
  intro w t divD code target
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  have hcode : code = (ca ++ cb) ++ (if isRem then
      [divD t, armIselInsI (.MSUB (zr d w) (zr t w) (zr rb w) (zr ra w))] else [divD d]) := by
    cases isRem <;> rfl
  rw [hcode, emitClean_append]
  refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
  rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
  have hts : isRem = true → XRegOrSp.reg t ∈ armScratch ∧ t ≠ ra ∧ t ≠ rb :=
    fun _ => armDiv_rem_tmp_spec ha hb hnotii hga hgb
  rcases hn' with rfl | rfl
  · exact armDiv3264_step_wp isSigned isRem .W32 d t ra rb hra hrb hd₂ hfr₂ hts
  · exact armDiv3264_step_wp isSigned isRem .W64 d t ra rb hra hrb hd₂ hfr₂ hts

private theorem armDiv816_wp [Host] (isSigned isRem : Bool) {n : Nat}
    (hn' : n = 8 ∨ n = 16) (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {ca cb : List Instr} {ra rb : XReg} {s : MachineData}
    (hd : XRegOrSp.reg d ∉ armScratch)
    (ha : armArgInIns .X16 pa = some (ca, ra)) (hb : armArgInIns .X17 pb = some (cb, rb))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    let divD : Instr :=
      if isSigned then armIselInsI (.SDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))
      else armIselInsI (.UDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))
    let post : List Instr :=
      if isRem then
        [divD, armIselInsI (.MSUB (zr d .W32) (zr d .W32) (zr .X17 .W32) (zr .X16 .W32))]
      else [divD]
    let target := if isRem then (if isSigned then va.srem vb else va % vb)
                  else (if vb == 0 then 0 else if isSigned then va.sdiv vb else va / vb)
    _root_.Program.wp (emitClean (ca ++ cb ++
        [armExt32I isSigned n .X16 ra, armExt32I isSigned n .X17 rb] ++ post))
      (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n target ∧
        armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s := by
  intro divD post target
  have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
  have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
  have hn64 : n ≤ 64 := Nat.le_trans hnw32 (by decide)
  have hn32 : n ≠ 32 := by rcases hn' with rfl | rfl <;> decide
  have ⟨hd16, hd17⟩ := xreg_ne_scratch_of_not_mem hd
  simp only [List.append_assoc]; rw [← List.append_assoc ca cb, emitClean_append]
  refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
  rintro s₂ ⟨hra, hrb, _, hneB, hd₂, _, hfr₂⟩
  simp only [emitClean_append, emitClean_cons, emitClean_nil]
  refine armScratch_cons x16_mem_scratch hd₂ hfr₂
      (armExt32_wp isSigned hn0 hnw32 .X16 ra s₂ va hra) fun s₂' hs₂' hd₂' hfr₂' => ?_
  have hrb' : (s₂'.regs.getXReg rb).toBitVec.setWidth n = vb := by
    rw [hs₂', Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneB.symm]; exact hrb
  refine armScratch_cons x17_mem_scratch hd₂' hfr₂'
      (armExt32_wp isSigned hn0 hnw32 .X17 rb s₂' vb hrb') fun s₃ hs₃ hd₃ hfr₃ => ?_
  have h16₃ :
      (s₃.regs.getXReg
          .X16).toBitVec.setWidth 32 = if isSigned then va.signExtend 32 else va.setWidth 32 := by
    rw [hs₃, Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide), hs₂']
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  have h17₃ :
      (s₃.regs.getXReg
          .X17).toBitVec.setWidth 32 = if isSigned then vb.signExtend 32 else vb.setWidth 32 := by
    rw [hs₃]; simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  cases isRem
  · rw [show (emitClean post : List Directive) =
        [if isSigned then ins (.SDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))
         else ins (.UDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))] by
      cases isSigned <;> rfl]
    refine armWrDst_after_scratch hn64 d (armDivDir_wp isSigned .W32 d .X16 .X17 s₃) hd₃ hfr₃ ?_
      (fun h => absurd h hn32)
    simp only [RegWidth.bits, MemWidth.bits, h16₃, h17₃, BitVec.setWidth_setWidth_of_le _ hn64,
      target]
    by_cases hvb0 : vb = 0
    · subst hvb0
      cases isSigned <;> (rcases hn' with rfl | rfl <;> rfl)
    · have hne32 : (if isSigned then vb.signExtend 32 else vb.setWidth 32) ≠ 0 := by
        cases isSigned; exact setWidth32_ne_zero hnw32 hvb0; exact signExtend32_ne_zero hnw32 hvb0
      rw [beq_false_of_ne hvb0]
      cases isSigned
      · simp only [Bool.false_eq_true, ↓reduceIte] at hne32 ⊢
        rw [beq_false_of_ne hne32]; exact udiv_subword_32 hn' va vb
      · simp only [↓reduceIte] at hne32 ⊢
        rw [beq_false_of_ne hne32]; exact sdiv_subword_32 hn' va vb
  · rw [show (emitClean post : List Directive) =
        [if isSigned then ins (.SDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))
         else ins (.UDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32)),
         ins (.MSUB (zr d .W32) (zr d .W32) (zr .X17 .W32) (zr .X16 .W32))] by
      cases isSigned <;> rfl]
    refine armWp_cons (armDivDir_wp isSigned .W32 d .X16 .X17 s₃) fun s₄ hs₄ => ?_
    refine armWp_mono (armMsubDir_wp .W32 d d .X17 .X16 s₄) fun s₅ hs₅ => ?_
    have hs₅' :
        s₅ = wr s₃ d (BitVec.setWidth 64 ((if isSigned then va.signExtend 32 else va.setWidth 32) -
        (if isSigned then (va.signExtend 32).sdiv (vb.signExtend 32) else va.setWidth 32 /
            vb.setWidth 32) *
        (if isSigned then vb.signExtend 32 else vb.setWidth 32))) := by
      rw [hs₅, hs₄]; simp only [wr_wr_same, RegWidth.bits, MemWidth.bits,
        Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, BitVec.setWidth_setWidth_of_le _
            (by decide : 32 ≤ 64),
        Reg64s.getXReg_setXReg_of_ne s₃.regs d .X16 _ hd16, Reg64s.getXReg_setXReg_of_ne s₃.regs d
        .X17 _ hd17,
        h16₃, h17₃, BitVec.setWidth_eq, divDir_mul_eq]
      cases isSigned <;> simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hs₅']
    refine ⟨⟨⟨hn64, ?_⟩, fun h => absurd h hn32⟩, hd₃,
      armFrame_scratch_wr hfr₃ (frame_wr d _ List.mem_cons_self maskNone)⟩
    simp only [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, target]
    cases isSigned
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← umod_eq_sub]; exact urem_subword_32 hn' va vb
    · simp only [↓reduceIte]; rw [← srem_eq_sub]; exact srem_subword_32 hn' va vb

private theorem armDiv3264_tail_wp [Host] (k : ArmDivK) (isSigned isRem : Bool) {n : Nat}
    (hn' : n = 32 ∨ n = 64) (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hnotii : ∀ ca' cb', pa = .imm ca' → pb = .imm cb' → False)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (heval : (if isRem then (if isSigned then va.srem vb else va % vb)
              else (if vb == 0 then 0 else if isSigned then va.sdiv vb else va / vb)) =
      armDivEval k va vb)
    (hk : (do
      let (ca, ra) ← armArgInIns .X16 pa; let (cb, rb) ← armArgInIns .X17 pb
      if isRem then
        let t : XReg := match (generalizing := false) pb with | .gpr _ => .X17 | .imm _ => .X16
        let divD :=
          if isSigned then armIselInsI (.SDIV (zr t (armWidthOf n)) (zr ra (armWidthOf n))
            (zr rb (armWidthOf n)))
          else armIselInsI (.UDIV (zr t (armWidthOf n)) (zr ra (armWidthOf n))
            (zr rb (armWidthOf n)))
        some (ca ++ cb ++
          [divD, armIselInsI (.MSUB (zr d (armWidthOf n)) (zr t (armWidthOf n))
            (zr rb (armWidthOf n)) (zr ra (armWidthOf n)))], maskNone)
      else
        let divD :=
          if isSigned then armIselInsI (.SDIV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (zr rb (armWidthOf n)))
          else armIselInsI (.UDIV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (zr rb (armWidthOf n)))
        some (ca ++ cb ++ [divD], maskNone)) = some (c, clob)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armDivEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  simp only [bind, Option.bind_eq_some_iff] at hk
  rcases hk with ⟨⟨ca', ra⟩, ha, ⟨cb', rb⟩, hb, htail⟩
  let t : XReg := match (generalizing := false) pb with | .gpr _ => .X17 | .imm _ => .X16
  have hceq : (if isRem then
        ca' ++ cb' ++
          [if isSigned then armIselInsI (.SDIV (zr t (armWidthOf n)) (zr ra (armWidthOf n))
              (zr rb (armWidthOf n)))
           else armIselInsI (.UDIV (zr t (armWidthOf n)) (zr ra (armWidthOf n))
              (zr rb (armWidthOf n))),
           armIselInsI (.MSUB (zr d (armWidthOf n)) (zr t (armWidthOf n))
              (zr rb (armWidthOf n)) (zr ra (armWidthOf n)))]
      else ca' ++ cb' ++
          [if isSigned then armIselInsI (.SDIV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
              (zr rb (armWidthOf n)))
           else armIselInsI (.UDIV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
              (zr rb (armWidthOf n)))]) = c ∧ maskNone = clob := by
    cases isRem <;> (simp only [↓reduceIte, Bool.false_eq_true] at htail ⊢
                     exact Prod.mk.inj (Option.some.inj htail))
  rcases hceq with ⟨rfl, rfl⟩
  exact armWp_mono (armDiv3264_fallback_wp isSigned isRem hn' pa pb d ha hb hnotii hga hgb hpa hpb)
    fun s' ⟨hg, hm, hfr⟩ => ⟨heval ▸ hg, hm, hfr⟩

private theorem armDivRemOp_runK [Host] (k : ArmDivK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (isSigned isRem : Bool)
    (hk : (do
      if ![8, 16, 32, 64].contains n then none
      else if n == 32 || n == 64 then
        let w := armWidthOf n
        match pa, pb with
        | .imm ca, .imm cb =>
          let res := if isRem then (if isSigned then ca.srem cb else ca % cb)
                     else if cb == 0 then 0 else if isSigned then ca.sdiv cb else ca / cb
          some (armMovImmI d (res.setWidth 64), maskNone)
        | _, _ =>
          let (ca, ra) ← armArgInIns .X16 pa; let (cb, rb) ← armArgInIns .X17 pb
          if isRem then
            let t : XReg := match pb with | .gpr _ => .X17 | .imm _ => .X16
            let divD :=
              if isSigned then armIselInsI (.SDIV (zr t w) (zr ra w) (zr rb w))
              else armIselInsI (.UDIV (zr t w) (zr ra w) (zr rb w))
            some (ca ++ cb ++
              [divD, armIselInsI (.MSUB (zr d w) (zr t w) (zr rb w) (zr ra w))], maskNone)
          else
            let divD :=
              if isSigned then armIselInsI (.SDIV (zr d w) (zr ra w) (zr rb w))
              else armIselInsI (.UDIV (zr d w) (zr ra w) (zr rb w))
            some (ca ++ cb ++ [divD], maskNone)
      else
        let (ca, ra) ← armArgInIns .X16 pa; let (cb, rb) ← armArgInIns .X17 pb
        let prep := [armExt32I isSigned n .X16 ra, armExt32I isSigned n .X17 rb]
        let divD :=
          if isSigned then armIselInsI (.SDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))
          else armIselInsI (.UDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))
        if isRem then
          some (ca ++ cb ++ prep ++
            [divD, armIselInsI (.MSUB (zr d .W32) (zr d .W32) (zr .X17 .W32) (zr .X16 .W32))],
            maskNone)
        else some (ca ++ cb ++ prep ++ [divD], maskNone)) = some (c, clob))
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (heval : (if isRem then (if isSigned then va.srem vb else va % vb)
              else (if vb == 0 then 0 else if isSigned then va.sdiv vb else va /
                  vb)) = armDivEval k va vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armDivEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only at hk; split at hk
  · cases hk
  · rename_i hn; replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    split at hk
    · rename_i hn3264
      have hn' : n = 32 ∨ n = 64 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hn3264; exact hn3264
      cases pa with
      | vec vr => exact vr.elim
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm cb =>
          dsimp only at hk; rcases Option.some.inj hk with ⟨rfl, rfl⟩
          have hca : ca = va := hpa; have hcb : cb = vb := hpb; subst hca; subst hcb
          refine armWp_mono (armImmPool_wp hn64 d s _) fun s' ⟨hg, hm, hfr⟩ => ⟨?_, hm, hfr⟩
          rwa [heval] at hg
        | gpr _ =>
          exact armDiv3264_tail_wp k isSigned isRem hn' _ _ d (fun _ _ _ h => by cases h)
            hga hgb hpa hpb heval hk
      | gpr _ =>
        exact armDiv3264_tail_wp k isSigned isRem hn' _ _ d (fun _ _ h _ => by cases h)
          hga hgb hpa hpb heval hk
    · rename_i hn816
      have hn' : n = 8 ∨ n = 16 := by
        rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn816 ⊢
      simp only [bind, Option.bind_eq_some_iff] at hk
      rcases hk with ⟨⟨ca, ra⟩, ha, ⟨cb, rb⟩, hb, htail⟩
      have hceq : (ca ++ cb ++ [armExt32I isSigned n .X16 ra, armExt32I isSigned n .X17 rb] ++
          if isRem then
            [if isSigned then armIselInsI (.SDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))
             else armIselInsI (.UDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32)),
             armIselInsI (.MSUB (zr d .W32) (zr d .W32) (zr .X17 .W32) (zr .X16 .W32))]
          else
            [if isSigned then armIselInsI (.SDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))
             else armIselInsI (.UDIV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))]) = c ∧
          maskNone = clob := by
        cases isRem <;> (simp only [↓reduceIte, Bool.false_eq_true] at htail ⊢
                         exact Prod.mk.inj (Option.some.inj htail))
      rcases hceq with ⟨rfl, rfl⟩
      exact armWp_mono (armDiv816_wp isSigned isRem hn' pa pb d hd ha hb hga hgb hpa hpb)
        fun s' ⟨hg, hm, hfr⟩ => ⟨heval ▸ hg, hm, hfr⟩

theorem armDivRemOp_wp [Host] (k : ArmDivK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armDivRemOpIns k n pa pb d = some (c, clob)) (hd : XRegOrSp.reg d ∉ armScratch)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armDivEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  cases k
  · dsimp only [armDivRemOpIns] at hc
    exact armDivRemOp_runK .udiv pa pb d false false hc hd hga hgb hpa hpb rfl
  · dsimp only [armDivRemOpIns] at hc
    exact armDivRemOp_runK .sdiv pa pb d true false hc hd hga hgb hpa hpb rfl
  · dsimp only [armDivRemOpIns] at hc
    exact armDivRemOp_runK .urem pa pb d false true hc hd hga hgb hpa hpb rfl
  · dsimp only [armDivRemOpIns] at hc
    exact armDivRemOp_runK .srem pa pb d true true hc hd hga hgb hpa hpb rfl

theorem armBswap_wp [Host] {n : Nat} (pa : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : (do
      if ![16, 32, 64].contains n then none
      else
        let (ca, ra) ← armArgInIns .X16 pa
        let dir := if n == 16 then armIselInsI (.REV16 (zr d .W32) (zr ra .W32))
                   else if n == 32 then armIselInsI (.REV (zr d .W32) (zr ra .W32))
                   else armIselInsI (.REV (zr d .W64) (zr ra .W64))
        some (ca ++ [dir], maskNone)) = some (c, clob))
    (hpa : armMach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (bswapBits va) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only at hc; split at hc
  · simp at hc
  · rename_i hn; replace hn := not_not_eq_true hn
    have hn' : n = 16 ∨ n = 32 ∨ n = 64 := by simpa using hn
    have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl | rfl <;> decide
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨⟨ca, ra⟩, ha, rfl, rfl⟩
    rw [emitClean_append, emitClean_cons, emitClean_nil]
    refine armWp_append (armArgIn_wp hn64 ha hpa) ?_
    rintro s₁ ⟨hra, hd₁, _, hfr₁⟩
    have hfr₁' : armMach.Frame armCondReads s s₁ armScratch [] maskNone :=
      hfr₁.weaken (fun x hr =>
        by simp only [List.mem_cons, List.not_mem_nil,
          or_false] at hr; subst hr; exact x16_mem_scratch)
        (fun v => v.elim) rfl
    rcases hn' with rfl | rfl | rfl
    · simp only [show (16 == 16) = true from rfl, ↓reduceIte]
      refine armWrDst_after_scratch (by decide) d (armDirFallsTo_wp (Q :=
          fun s' => s' = wr s₁ d (BitVec.setWidth 64
        ((((s₁.regs.getXReg ra).toBitVec.setWidth 32 &&& 0x00FF00FF00FF00FF#32) <<< 8) |||
         (((s₁.regs.getXReg ra).toBitVec.setWidth 32 &&& 0xFF00FF00FF00FF00#32) >>> 8))))
           fun {_} p next jmp Q hk => by
        simp only [t_step_simp]; exact hk _ rfl) hd₁ hfr₁' ?_ (fun h => by cases h)
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64), bswap_rev16_32,
        BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32), hra]
    · simp only [show (32 == 16) = false from rfl, show (32 == 32) = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      refine armWrDst_after_scratch (by decide) d (armDirFallsTo_wp (Q :=
          fun s' => s' = wr s₁ d (BitVec.setWidth 64 (bswapBits va)))
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp] at hra ⊢; rw [hra, bswap_rev_32]; exact hk _ rfl) hd₁ hfr₁'
        (by rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq])
        (fun _ => rfl)
    · simp only [show (64 == 16) = false from rfl, show (64 == 32) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      refine armWrDst_after_scratch (by decide) d (armDirFallsTo_wp (Q :=
          fun s' => s' = wr s₁ d (bswapBits va))
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp, BitVec.setWidth_eq] at hra ⊢
          rw [hra, bswap_rev_64]; exact hk _ rfl)
        hd₁ hfr₁' (BitVec.setWidth_eq _) (fun h => by cases h)

inductive ArmBitK | clz | cls | rbit | ctz

@[expose, reducible]
def armBitCode (k : ArmBitK) (w : RegWidth) (d ra : XReg) : List Directive :=
  match k with
  | .clz => [ins (.CLZ (zr d w) (zr ra w))]
  | .cls => [ins (.CLS (zr d w) (zr ra w))]
  | .rbit => [ins (.RBIT (zr d w) (zr ra w))]
  | .ctz => [ins (.RBIT (zr d w) (zr ra w)), ins (.CLZ (zr d w) (zr d w))]

@[expose, reducible]
def armBitCodeI (k : ArmBitK) (w : RegWidth) (d ra : XReg) : List Instr :=
  match k with
  | .clz => [armIselInsI (.CLZ (zr d w) (zr ra w))]
  | .cls => [armIselInsI (.CLS (zr d w) (zr ra w))]
  | .rbit => [armIselInsI (.RBIT (zr d w) (zr ra w))]
  | .ctz => [armIselInsI (.RBIT (zr d w) (zr ra w)), armIselInsI (.CLZ (zr d w) (zr d w))]

@[expose, reducible]
def armBitEval (k : ArmBitK) {n : Nat} (x : BitVec n) : BitVec n :=
  match k with
  | .clz => x.clz
  | .cls => (if x.msb then (~~~x).clz else x.clz) - 1#n
  | .rbit => x.reverse
  | .ctz => x.reverse.clz

private theorem armBitOp_step_wp [Host] (k : ArmBitK) (w : RegWidth) (d ra : XReg)
    {va : BitVec w.bits} {s s₁ : MachineData}
    (hra : (s₁.regs.getXReg ra).toBitVec.setWidth w.bits = va)
    (hd₁ : s₁.dmem = s.dmem) (hfr₁ : armMach.Frame armCondReads s s₁ armScratch [] maskNone) :
    _root_.Program.wp (emitClean (armBitCodeI k w d ra)) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) w.bits (armBitEval k va) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s₁ := by
  have hn64 : w.bits ≤ 64 := by cases w <;> decide
  rw [show emitClean (armBitCodeI k w d ra) = armBitCode k w d ra by cases k <;> rfl]
  cases k
  · refine armWrDst_after_scratch hn64 d (armDirFallsTo_wp (Q :=
      fun s' => s' = wr s₁ d (va.clz.setWidth 64)) fun {_} _ _ _ _ hk => by
        dsimp only [armBitCode, ins]
        cases w <;> (simp only [t_step_simp, BitVec.setWidth_eq] at hra ⊢
                     rw [hra]; exact hk _ rfl))
      hd₁ hfr₁ (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]) (fun _ => rfl)
  · refine armWrDst_after_scratch hn64 d (armDirFallsTo_wp (Q :=
      fun s' => s' = wr s₁ d ((armBitEval .cls va).setWidth 64)) fun {_} _ _ _ _ hk => by
        dsimp only [armBitCode, ins]
        cases w <;> (simp only [t_step_simp, BitVec.setWidth_eq] at hra ⊢
                     rw [hra]; exact hk _ rfl))
      hd₁ hfr₁ (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]) (fun _ => rfl)
  · refine armWrDst_after_scratch hn64 d (armDirFallsTo_wp (Q :=
      fun s' => s' = wr s₁ d (va.reverse.setWidth 64)) fun {_} _ _ _ _ hk => by
        dsimp only [armBitCode, ins]
        cases w <;> (simp only [t_step_simp, BitVec.setWidth_eq] at hra ⊢
                     rw [hra]; exact hk _ rfl))
      hd₁ hfr₁ (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]) (fun _ => rfl)
  · refine armWp_cons (armDirFallsTo_wp (Q := fun s' => s' = wr s₁ d (va.reverse.setWidth 64))
      fun {_} _ _ _ _ hk => by
        dsimp only [armBitCode, ins]
        cases w <;> (simp only [t_step_simp, BitVec.setWidth_eq] at hra ⊢
                     rw [hra]; exact hk _ rfl))
      fun s₂ hs₂ => ?_
    subst hs₂
    refine armWp_mono (armDirFallsTo_wp (Q :=
        fun s' => s' = wr (wr s₁ d (va.reverse.setWidth 64)) d (va.reverse.clz.setWidth 64))
      fun {_} _ _ _ _ hk => by
        cases w <;>
          (simp only [t_step_simp, Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
            BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]; exact hk _ rfl))
      fun s₃ hs₃ => ?_
    rw [hs₃, wr_wr_same]
    refine ⟨⟨⟨hn64, ?_⟩, fun hn32 => by
      cases w
      · exact get_wr_same s₁ d _
      · simp [RegWidth.bits, MemWidth.bits] at hn32⟩, hd₁,
      armFrame_scratch_wr hfr₁ (frame_wr d _ List.mem_cons_self maskNone)⟩
    rw [show armMach.getGpr (wr s₁ d (va.reverse.clz.setWidth 64)) (.reg d) =
      get (wr s₁ d (va.reverse.clz.setWidth 64)) (.reg d) from rfl,
      get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]

theorem armBitOp_wp [Host] (k : ArmBitK) {n : Nat} (pa : PArg Reg Empty ArmCond (.bits n))
    (d : XReg)
    {va : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : (do
      if !(n == 32 || n == 64) then none
      else let (ca, ra) ← armArgInIns .X16 pa
           some (ca ++ armBitCodeI k (armWidthOf n) d ra, maskNone)) = some (c, clob))
    (hpa : armMach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBitEval k va) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only at hc; split at hc
  · cases hc
  · rename_i hn3264
    have hn' : n = 32 ∨ n = 64 := by cases h32 : (n == 32) <;> cases h64 : (n == 64) <;> simp_all
    have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨⟨ca, ra⟩, ha, rfl, rfl⟩
    rw [emitClean_append]
    refine armWp_append (armArgIn_wp hn64 ha hpa) ?_
    rintro s₁ ⟨hra, hd₁, _, hfr₁⟩
    have hfr₁' : armMach.Frame armCondReads s s₁ armScratch [] maskNone :=
      hfr₁.weaken (fun x hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr; exact x16_mem_scratch)
        (fun v => v.elim) rfl
    rcases hn' with rfl | rfl
    · exact armBitOp_step_wp k .W32 d ra hra hd₁ hfr₁'
    · exact armBitOp_step_wp k .W64 d ra hra hd₁ hfr₁'


end LeanQbe.T.Arm64
