module

public import LeanQbe.T.Arm64.Isel
public import LeanQbe.T.Arm64.IselBitLemmas
public import LeanQbe.T.OpsLemmas
public import LeanQbe.T.AbiLemmas
public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.IselStepAttr

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 1a

Core `Program.wp` / `FallsTo` bridge, scratch framing, move/branch/clearFlags/load/store
`GprTarget` proofs (including arbitrary-64-bit displacements, `.SP` unaligned routing via `.X16`,
bit-0 `TBNZ` ignoring upper `.bool` garbage bits, and `.bool .flag` stores), shared bitfield /
division / carry / borrow / byte-swap arithmetic lemmas, and non-`op` `NoLab` theorems.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-! ## 1. Framing helpers -/

theorem armFrame_upd_regs {s s' : MachineData} {gClob : List Reg} {fClob : FlagMask}
    (hkeep : ∀ r, r ∉ gClob → get s' r = get s r)
    (hflg : fClob = maskAll ∨ fClob = maskNZCV ∧
      (∀ c, FlagMask.disjoint (armCondReads c) maskNZCV = true →
        c.interp s'.status = c.interp s.status) ∨
      s'.status = s.status) :
    armMach.Frame armCondReads s s' gClob [] fClob := by
  refine ⟨hkeep, fun v => v.elim, ?_⟩
  rcases hflg with rfl | ⟨rfl, hnzcv⟩ | hst
  · intro c hdisj
    cases c <;> simp [FlagMask.disjoint, armCondReads, maskAll, maskN, maskZ, maskC, maskV] at hdisj
  · exact hnzcv
  · intro c _; simp [hst]

theorem armFrame_nzcv {s s' : MachineData} {gClob : List Reg}
    (hkeep : ∀ r, r ∉ gClob → get s' r = get s r) :
    armMach.Frame armCondReads s s' gClob [] maskNZCV :=
  armFrame_upd_regs hkeep (Or.inr (Or.inl ⟨rfl, fun c hdisj => by
    cases c <;>
      simp [FlagMask.disjoint, armCondReads, maskNZCV, maskN, maskZ, maskC, maskV] at hdisj⟩))

theorem armFrame_status_eq {s s' : MachineData} {gClob : List Reg} {fClob : FlagMask}
    (hkeep : ∀ r, r ∉ gClob → get s' r = get s r) (hst : s'.status = s.status) :
    armMach.Frame armCondReads s s' gClob [] fClob :=
  armFrame_upd_regs hkeep (Or.inr (Or.inr hst))

theorem xreg_ne_scratch_of_not_mem {x : XReg} (hx : XRegOrSp.reg x ∉ armScratch) :
    x ≠ .X16 ∧ x ≠ .X17 := by
  have ⟨h1, h2⟩ := ne_of_not_mem_armScratch hx
  exact ⟨fun e => h1 (congrArg XRegOrSp.reg e), fun e => h2 (congrArg XRegOrSp.reg e)⟩

theorem frame_wr {s : MachineData} (x : XReg) (v : BitVec 64) {gClob : List Reg}
    (hx : XRegOrSp.reg x ∈ gClob) (fClob : FlagMask) :
    armMach.Frame armCondReads s (wr s x v) gClob [] fClob :=
  armFrame_status_eq (fun r hr => get_wr_of_ne s x v r fun e => hr (e ▸ hx)) rfl

theorem frame_setStatus {s : MachineData} (st : StatusFlags) (gClob : List Reg) :
    armMach.Frame armCondReads s { s with status := st } gClob [] maskNZCV :=
  armFrame_nzcv fun _ _ => rfl

theorem armFrame_scratch2 {s s₁ s₂ : MachineData}
    (h1 : armMach.Frame armCondReads s s₁ [.reg .X16] [] maskNone)
    (h2 : armMach.Frame armCondReads s₁ s₂ [.reg .X17] [] maskNone) :
    armMach.Frame armCondReads s s₂ armScratch [] maskNone :=
  (h1.trans h2).weaken (fun _ hx => hx) (fun v => v.elim) rfl

theorem x16_mem_scratch : XRegOrSp.reg .X16 ∈ armScratch := by simp [armScratch]
theorem x17_mem_scratch : XRegOrSp.reg .X17 ∈ armScratch := by simp [armScratch]

/-! ## 2. Low-level directive `Program.wp` builders & operand materialization -/

@[t_step_simp]
theorem Reg64s_getXReg_setXReg_of_ne' (regs : Reg64s) (a b : XReg) (v : BitVec 64)
    (h : a ≠ b) : (regs.setXReg a v).getXReg b = regs.getXReg b :=
  Reg64s.getXReg_setXReg_of_ne regs a b v h

theorem armCset64_wp [Host] (d : XReg) (c : ArmCond) (s : MachineData) :
    _root_.Program.wp [armCset64 d c]
      (fun s' => s' = wr s d (BitVec.ofNat 64 (c.interp s.status).toNat))
      (fun _ _ => False) s := by
  refine armDirFallsTo_wp (by
    intro _ p next jmp P hk
    simp only [t_step_simp]
    rw [show (armNegCond c).toKraken.interp s.status = !(c.interp s.status) from
      armNegCond_interp c s.status]
    cases hc : c.interp s.status
    · simp only [Bool.not_false, ↓reduceIte, BitVec.setWidth_eq]
      exact hk _ (by simp [wr, hc])
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq]
      exact hk _ (by simp [wr, hc]))

local macro "close_armMov_ft" hk:ident : tactic =>
  `(tactic| (
    intro _ p next jmp P hkP
    simp only [t_step_simp]
    rw [Int64.toInt_ofNat_of_lt (by omega : _ < 2 ^ 63), BitVec.ofInt_natCast, bv64_mask16_eq $hk]
    exact hkP _ rfl
  ))

@[scoped isel_step]
theorem fallsTo_movz (d : XReg) (k : Nat) (hk : k < 65536) (sh : MovShift .W64)
    (s : MachineData) :
    armDirFallsTo (ins (w := .W64) (.MOVZ (zr d .W64) (.int64 (Int64.ofNat k)) sh)) s
      (· = wr s d (BitVec.ofNat 64 k <<< sh.toNat)) := by
  close_armMov_ft hk

@[scoped isel_step]
theorem fallsTo_movn (d : XReg) (k : Nat) (hk : k < 65536) (sh : MovShift .W64)
    (s : MachineData) :
    armDirFallsTo (ins (w := .W64) (.MOVN (zr d .W64) (.int64 (Int64.ofNat k)) sh)) s
      (· = wr s d (~~~(BitVec.ofNat 64 k <<< sh.toNat))) := by
  close_armMov_ft hk

@[scoped isel_step]
theorem fallsTo_movk (d : XReg) (k : Nat) (hk : k < 65536) (sh : MovShift .W64)
    (s : MachineData) :
    armDirFallsTo (ins (w := .W64) (.MOVK (zr d .W64) (.int64 (Int64.ofNat k)) sh)) s
      (· = wr s d
        (((s.regs.getXReg d).toBitVec &&& ~~~(0xFFFF#64 <<< sh.toNat)) |||
          (BitVec.ofNat 64 k <<< sh.toNat))) := by
  close_armMov_ft hk

@[scoped isel_step]
theorem fallsTo_orrImm64 (d : XReg) (c : BitVec 64) (s : MachineData) :
    armDirFallsTo (ins (.ORR_i (.low (.reg d) .W64) (xzr .W64) (.int64 (Int64.ofBitVec c)))) s
      (· = wr s d c) :=
  fun {_} _ _ _ _ hk => by
    simp only [t_step_simp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64]
    rw [ofInt_toInt_ofBitVec, BitVec.zero_or]; exact hk _ rfl

theorem armMovImm3Chunk_wp [Host] (d : XReg) (c : BitVec 64) {is : List Instr}
    (h : armMovImm3Chunk? d c = some is) (s : MachineData) :
    _root_.Program.wp (emitClean is) (fun s' => s' = wr s d c) (fun _ _ => False) s := by
  dsimp only [armMovImm3Chunk?] at h
  split at h
  · rename_i k1 sh1 k2 sh2 k3 sh3 h3; cases h
    obtain ⟨hk1, hk2, hk3, heq⟩ := armMovz3_eq h3
    simp only [emitClean_cons, emitClean_nil, armMovzI, armMovkI]
    isel_steps
    · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same, heq]
    all_goals assumption
  · split at h
    · rename_i k1 sh1 k2 sh2 k3 sh3 h3; cases h
      obtain ⟨hk1, hk2, hk3, heq⟩ := armMovz3_eq h3
      simp only [emitClean_cons, emitClean_nil, armMovnI, armMovkI]
      isel_steps
      · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same]
        rw [movk_not_step _ hk2, movk_not_step _ hk3, heq, BitVec.not_not]
      · exact xor_0xFFFF_lt hk3
      · exact xor_0xFFFF_lt hk2
      · exact hk1
    · cases h

theorem armMovImm_wp [Host] (d : XReg) (c : BitVec 64) (s : MachineData) :
    _root_.Program.wp (emitClean (armMovImmI d c))
      (fun s' => s' = wr s d c) (fun _ _ => False) s := by
  dsimp only [armMovImmI]
  split
  · rename_i hc0; have hcz := beq_iff_eq.mp hc0; subst hcz
    simp only [emitClean_cons, emitClean_nil, armMovzI]
    isel_steps; · simp [BitVec.shiftLeft_zero]
    · decide
  · split
    · rename_i hcm1; have hcm := beq_iff_eq.mp hcm1; subst hcm
      simp only [emitClean_cons, emitClean_nil, armMovnI]
      isel_steps; · simp [BitVec.shiftLeft_zero]
      · decide
    · split
      · rename_i k sh h1; obtain ⟨hk, heq⟩ := armMovz1_eq h1
        simp only [emitClean_cons, emitClean_nil, armMovzI]
        isel_steps; · simp [heq]
        · exact hk
      · split
        · rename_i k sh h1; obtain ⟨hk, heq⟩ := armMovz1_eq h1
          simp only [emitClean_cons, emitClean_nil, armMovnI]
          isel_steps; · rw [heq, BitVec.not_not]
          · exact hk
        · split
          · simp only [emitClean_cons, emitClean_nil, armOrrImm64I]; isel_steps; rfl
          · split
            · rename_i k1 sh1 k2 sh2 h2; obtain ⟨hk1, hk2, heq⟩ := armMovz2_eq h2
              simp only [emitClean_cons, emitClean_nil, armMovzI, armMovkI]
              isel_steps
              · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same, heq]
              all_goals assumption
            · split
              · rename_i k1 sh1 k2 sh2 h2; obtain ⟨hk1, hk2, heq⟩ := armMovz2_eq h2
                have hs2 : sh2.toNat < 64 := by cases sh2 <;> decide
                simp only [emitClean_cons, emitClean_nil, armMovnI, armMovkI]
                isel_steps
                · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same,
                    movk_not_pair_comp hk2 hs2 heq]
                · exact xor_0xFFFF_lt hk2
                · exact hk1
              · split
                · rename_i is ho1
                  obtain ⟨base, k, sh, hk, rfl, heq⟩ := armMovImmOrrMovk1_spec ho1
                  simp only [emitClean_cons, emitClean_nil, armOrrImm64I, armMovkI]
                  isel_steps
                  · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same,
                      heq]
                  · exact hk
                · split
                  · rename_i is h3; exact armMovImm3Chunk_wp d c h3 s
                  · split
                    · rename_i is ho2
                      obtain ⟨base, k1, k2, sh1, sh2, hk1, hk2, rfl, heq⟩ :=
                        armMovImmOrrMovk2_spec ho2
                      simp only [emitClean_cons, emitClean_nil, armOrrImm64I, armMovkI]
                      isel_steps
                      · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
                          wr_wr_same, heq]
                      all_goals assumption
                    · obtain ⟨hk0, hk1, hk2, hk3, heq⟩ := armMovz4_eq c
                      simp only [armMovImm4I, emitClean_cons, emitClean_nil, armMovzI, armMovkI]
                      isel_steps
                      · simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
                          wr_wr_same, MovShift.toNat, heq]
                      all_goals assumption

theorem armImm12_some {n : Nat} {c : BitVec n} {ei : ExtOrImmReg}
    (_hn : n ≤ 64) (h : armImm12? c = some ei) :
    ∀ w : RegWidth, ∀ [Labels] (p : Std.Rco Int64) (regs : Reg64s),
      ExtOrImmReg.interp (w := w) ei regs p = (c.setWidth n).setWidth w.bits := by
  dsimp only [armImm12?] at h
  split at h
  · rename_i hlt
    have hlt' : c.toNat < 4096 := Nat.blt_eq.mp hlt
    rcases Option.some.inj h with rfl
    intro w _ p regs
    simp only [ExtOrImmReg.interp, ConstExpr.interp!, BitVec.setWidth_eq]
    rw [Int64.toInt_ofNat_of_lt (by omega : c.toNat < 2 ^ 63), BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp
  · split at h
    · rename_i hand
      simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hand
      rcases hand with ⟨hlt, hmod⟩
      rcases Option.some.inj h with rfl
      intro w _ p regs
      simp only [ExtOrImmReg.interp, ConstExpr.interp!, BitVec.setWidth_eq]
      rw [Int64.toInt_ofNat_of_lt (by omega : c.toNat / 4096 < 2 ^ 63)]
      have hsh : ((c.toNat / 4096 : Nat) : Int) <<< 12 = (c.toNat : Int) := by
        rw [Int.shiftLeft_eq]
        have hmul : c.toNat / 4096 * 4096 = c.toNat := by omega
        omega
      rw [hsh, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      simp
    · cases h

theorem reg_beq_self (a : Reg) : (a == a) = true := by
  cases a with | SP => rfl | reg x => cases x <;> rfl

theorem reg_beq_eq {a b : Reg} (h : (a == b) = true) : a = b := by
  cases a with
  | SP => cases b <;> first | rfl | cases h
  | reg x => cases b with | SP => cases h | reg y => cases x <;> cases y <;> first | rfl | cases h

private theorem reg_not_contains_of_mem {r : Reg} {l : List Reg}
    (hm : r ∈ l) (hc : l.contains r = false) : False := by
  induction l with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [List.contains, List.elem_cons] at hc
    rcases List.mem_cons.mp hm with rfl | hmem
    · rw [reg_beq_self] at hc; cases hc
    · cases hrx : (r == x)
      · rw [hrx] at hc; exact ih hmem (by simpa using hc)
      · rw [hrx] at hc; simp at hc

theorem armHasScr_eq {scr : List (Reg × BitVec 64)} {tmp : XReg} {c64 : BitVec 64}
    {s : MachineData} (hscr : ScrOk armMach armScratch scr s)
    (hhas : armHasScr scr tmp c64 = true) : (s.regs.getXReg tmp).toBitVec = c64 := by
  dsimp only [armHasScr] at hhas
  rw [List.any_eq_true] at hhas
  rcases hhas with ⟨⟨r, v⟩, hmem, hp⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨hr, rfl⟩
  have hrt := reg_beq_eq hr; subst hrt
  exact (hscr (.reg tmp, v) hmem).2

theorem scrOk_nil (s : MachineData) : ScrOk armMach armScratch [] s := by
  intro p hp; cases hp

theorem scrOk_killScr {scr : List (Reg × BitVec 64)} (gClob : List Reg) {s : MachineData}
    (hscr : ScrOk armMach armScratch scr s) :
    ScrOk armMach armScratch (armKillScr gClob scr) s := by
  intro p hp; dsimp only [armKillScr] at hp; rw [List.mem_filter] at hp; exact hscr p hp.1

theorem scrOk_of_keeps {scr : List (Reg × BitVec 64)} {s s' : MachineData}
    (hscr : ScrOk armMach armScratch scr s)
    (hk : ∀ r ∈ armScratch, armMach.getGpr s' r = armMach.getGpr s r) :
    ScrOk armMach armScratch scr s' := by
  intro p hp; have ⟨hs, hv⟩ := hscr p hp; exact ⟨hs, (hk p.1 hs).trans hv⟩

theorem scrOk_kill_of_keeps {scr : List (Reg × BitVec 64)} {gClob : List Reg} {s s' : MachineData}
    (hscr : ScrOk armMach armScratch scr s)
    (hk : ∀ r ∈ armScratch, r ∉ gClob → armMach.getGpr s' r = armMach.getGpr s r) :
    ScrOk armMach armScratch (armKillScr gClob scr) s' := by
  intro p hp; dsimp only [armKillScr] at hp; rw [List.mem_filter] at hp
  have hnc : p.1 ∉ gClob := fun hm =>
    reg_not_contains_of_mem hm (Bool.eq_false_iff.mpr fun h => by simp [h] at hp)
  have ⟨hs, hv⟩ := hscr p hp.1; exact ⟨hs, (hk p.1 hs hnc).trans hv⟩

theorem scrOk_wr {scr : List (Reg × BitVec 64)} {tmp : XReg} {c64 : BitVec 64} {s : MachineData}
    (hscr : ScrOk armMach armScratch scr s) (htmp : XRegOrSp.reg tmp ∈ armScratch) :
    ScrOk armMach armScratch (armSetScr scr tmp c64) (wr s tmp c64) := by
  intro p hp; dsimp only [armSetScr] at hp; rw [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact ⟨htmp, get_wr_same s tmp c64⟩
  · exact scrOk_kill_of_keeps hscr
      (fun r _ hr => get_wr_of_ne s tmp c64 r fun e => hr (e ▸ by simp)) p hp

theorem scrOk_wr_kill {scr : List (Reg × BitVec 64)} {tmp : XReg} {v : BitVec 64}
    {s : MachineData} (hscr : ScrOk armMach armScratch scr s) :
    ScrOk armMach armScratch (armKillScr [.reg tmp] scr) (wr s tmp v) :=
  scrOk_kill_of_keeps hscr fun r _ hr => get_wr_of_ne s tmp v r fun e => hr (e ▸ by simp)

theorem scrOk_wr_nonScr {scr : List (Reg × BitVec 64)} {d : XReg} {v : BitVec 64}
    {s : MachineData} (hscr : ScrOk armMach armScratch scr s)
    (hd : XRegOrSp.reg d ∉ armScratch) : ScrOk armMach armScratch scr (wr s d v) :=
  scrOk_of_keeps hscr fun r hr => get_wr_of_ne s d v r fun e => hd (e ▸ hr)

private theorem armMovImmScr_wp_core [Host] {scr : List (Reg × BitVec 64)} (tmp : XReg)
    (c64 : BitVec 64) {s : MachineData} (hscr : ScrOk armMach armScratch scr s) :
    let (ci, scr') := armMovImmScr scr tmp c64
    _root_.Program.wp (emitClean ci) (fun s' =>
      (s'.regs.getXReg tmp).toBitVec = c64 ∧
      (∀ x, x ≠ tmp → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg tmp] [] maskNone ∧
      (XRegOrSp.reg tmp ∈ armScratch → ScrOk armMach armScratch scr' s'))
      (fun _ _ => False) s := by
  dsimp only [armMovImmScr]
  by_cases hhas : armHasScr scr tmp c64 = true
  · simp only [hhas, ↓reduceIte, emitClean_nil]
    exact armWp_nil ⟨armHasScr_eq hscr hhas, fun _ _ => rfl, rfl, rfl, rfl,
      Machine.Frame.refl (M := armMach) armCondReads s [.reg tmp] [] maskNone, fun _ => hscr⟩
  · simp only [hhas, Bool.false_eq_true, ↓reduceIte]
    refine armWp_mono (armMovImm_wp tmp c64 s) ?_
    rintro s' rfl
    refine ⟨by simp, fun x hx => Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm,
      by simp, rfl, rfl, frame_wr tmp c64 List.mem_cons_self maskNone,
      fun htmp => scrOk_wr hscr htmp⟩

theorem armMovImmScr_wp [Host] {scr : List (Reg × BitVec 64)} {tmp : XReg}
    (htmp : XRegOrSp.reg tmp ∈ armScratch) (c64 : BitVec 64) {s : MachineData}
    (hscr : ScrOk armMach armScratch scr s) :
    let (ci, scr') := armMovImmScr scr tmp c64
    _root_.Program.wp (emitClean ci) (fun s' =>
      (s'.regs.getXReg tmp).toBitVec = c64 ∧
      (∀ x, x ≠ tmp → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg tmp] [] maskNone ∧
      ScrOk armMach armScratch scr' s') (fun _ _ => False) s :=
  armWp_mono (armMovImmScr_wp_core tmp c64 hscr) fun _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨h1, h2, h3, h4, h5, h6, h7 htmp⟩

private theorem armArgInScr_wp_core [Host] {n : Nat} (hn : n ≤ 64) {scr : List (Reg × BitVec 64)}
    {tmp : XReg} {pa : PArg Reg Empty ArmCond (.bits n)} {v : BitVec n} {s : MachineData}
    {ca : List Instr} {ra : XReg} {scr' : List (Reg × BitVec 64)}
    (ha : armArgInScr scr tmp pa = some (ca, ra, scr'))
    (hp : armMach.PArgHolds s (.bits n) pa v) (hscr : ScrOk armMach armScratch scr s) :
    _root_.Program.wp (emitClean ca) (fun s' =>
      (s'.regs.getXReg ra).toBitVec.setWidth n = v ∧
      (∀ x, x ≠ tmp → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg tmp] [] maskNone ∧
      (XRegOrSp.reg tmp ∈ armScratch → ScrOk armMach armScratch scr' s') ∧
      ((∃ x, pa = .gpr (.reg x)) → s' = s)) (fun _ _ => False) s := by
  cases pa with
  | vec vr => exact vr.elim
  | gpr r => cases r with
    | SP => simp [armArgInScr] at ha
    | reg x =>
      simp only [armArgInScr, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl, rfl⟩
      refine armWp_nil ⟨?_, fun _ _ => rfl, rfl, rfl, rfl,
        Machine.Frame.refl (M := armMach) armCondReads s [.reg tmp] [] maskNone,
        fun _ => hscr, fun _ => rfl⟩
      simpa [Machine.PArgHolds, GprHolds, armMach, get_reg] using hp.2
  | imm c =>
    simp only [armArgInScr, Option.some.injEq, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, rfl, rfl⟩
    simp only [Machine.PArgHolds] at hp; subst hp
    refine armWp_mono (armMovImmScr_wp_core tmp (c.setWidth 64) hscr) ?_
    rintro s' ⟨hr, hx, hsp, hdm, hst, hfr, hscr'⟩
    refine ⟨?_, hx, hsp, hdm, hst, hfr, hscr', fun ⟨_, h⟩ => by cases h⟩
    rw [hr, BitVec.setWidth_setWidth_of_le _ hn, BitVec.setWidth_eq]

theorem armArgInScr_wp [Host] {n : Nat} (hn : n ≤ 64) {scr : List (Reg × BitVec 64)} {tmp : XReg}
    (htmp : XRegOrSp.reg tmp ∈ armScratch) {pa : PArg Reg Empty ArmCond (.bits n)}
    {v : BitVec n} {s : MachineData} {ca : List Instr} {ra : XReg} {scr' : List (Reg × BitVec 64)}
    (ha : armArgInScr scr tmp pa = some (ca, ra, scr'))
    (hp : armMach.PArgHolds s (.bits n) pa v)
    (hscr : ScrOk armMach armScratch scr s) :
    _root_.Program.wp (emitClean ca) (fun s' =>
      (s'.regs.getXReg ra).toBitVec.setWidth n = v ∧
      (∀ x, x ≠ tmp → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg tmp] [] maskNone ∧
      ScrOk armMach armScratch scr' s' ∧
      ((∃ x, pa = .gpr (.reg x)) → s' = s)) (fun _ _ => False) s :=
  armWp_mono (armArgInScr_wp_core hn ha hp hscr) fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨h1, h2, h3, h4, h5, h6, h7 htmp, h8⟩

theorem armArgIn_wp [Host] {n : Nat} (hn : n ≤ 64) {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {v : BitVec n} {s : MachineData}
    {ca : List Instr} {ra : XReg}
    (ha : armArgInIns tmp pa = some (ca, ra)) (hp : armMach.PArgHolds s (.bits n) pa v) :
    _root_.Program.wp (emitClean ca) (fun s' =>
      (s'.regs.getXReg ra).toBitVec.setWidth n = v ∧
      s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg tmp] [] maskNone) (fun _ _ => False) s := by
  obtain ⟨⟨ci, ri, sc'⟩, h1, rfl, rfl⟩ := Option.map_eq_some_iff.mp ha
  exact armWp_mono (armArgInScr_wp_core hn h1 hp (scrOk_nil s))
    fun _ ⟨hr, _, _, hdm, hst, hfr, _⟩ => ⟨hr, hdm, hst, hfr⟩

theorem armArgs2Scr_wp [Host] {n₁ n₂ : Nat} (hn₁ : n₁ ≤ 64) (hn₂ : n₂ ≤ 64)
    {scr : List (Reg × BitVec 64)}
    {pa : PArg Reg Empty ArmCond (.bits n₁)} {pb : PArg Reg Empty ArmCond (.bits n₂)}
    {va : BitVec n₁} {vb : BitVec n₂} {s : MachineData}
    {ca cb : List Instr} {ra rb : XReg} {scr₁ scr₂ : List (Reg × BitVec 64)}
    (ha : armArgInScr scr .X16 pa = some (ca, ra, scr₁))
    (hb : armArgInScr scr₁ .X17 pb = some (cb, rb, scr₂))
    (hpa : armMach.PArgHolds s (.bits n₁) pa va) (hpb : armMach.PArgHolds s (.bits n₂) pb vb)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s) :
    _root_.Program.wp (emitClean (ca ++ cb)) (fun s' =>
      (s'.regs.getXReg ra).toBitVec.setWidth n₁ = va ∧
      (s'.regs.getXReg rb).toBitVec.setWidth n₂ = vb ∧
      ra ≠ .X17 ∧ rb ≠ .X16 ∧
      s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' armScratch [] maskNone ∧
      ScrOk armMach armScratch scr₂ s' ∧
      ((∃ x, pa = .gpr (.reg x)) → s'.regs.getXReg .X16 = s.regs.getXReg .X16))
      (fun _ _ => False) s := by
  have hneA : ra ≠ .X17 := by
    cases pa with
    | vec vr => exact vr.elim
    | imm _ => simp [armArgInScr] at ha; rcases ha with ⟨rfl, rfl, rfl⟩; decide
    | gpr r => cases r with
      | SP => simp [armArgInScr] at ha
      | reg x =>
        simp [armArgInScr] at ha; rcases ha with ⟨rfl, rfl, rfl⟩
        exact (xreg_ne_scratch_of_not_mem (hga (.reg x) (by simp [PArg.gprs]))).2
  have hneB : rb ≠ .X16 := by
    cases pb with
    | vec vr => exact vr.elim
    | imm _ => simp [armArgInScr] at hb; rcases hb with ⟨rfl, rfl, rfl⟩; decide
    | gpr r => cases r with
      | SP => simp [armArgInScr] at hb
      | reg x =>
        simp [armArgInScr] at hb; rcases hb with ⟨rfl, rfl, rfl⟩
        exact (xreg_ne_scratch_of_not_mem (hgb (.reg x) (by simp [PArg.gprs]))).1
  rw [emitClean_append]
  refine armWp_append (armArgInScr_wp hn₁ x16_mem_scratch ha hpa hscr) ?_
  rintro s₁ ⟨hra₁, _, _, hdmem₁, hst₁, hfr₁, hscr₁, hpa_eq₁⟩
  have hpb₁ : armMach.PArgHolds s₁ (.bits n₂) pb vb :=
    Machine.PArgHolds.frame hfr₁ hpb (fun r hr => by
      subst hr; have hg := hgb r (by simp [PArg.gprs])
      cases r with | SP => intro h; simp at h | reg x => simp [armScratch] at hg ⊢; exact hg.1)
      (fun v => v.elim) (fun _ ht => nomatch ht)
  refine armWp_mono (armArgInScr_wp hn₂ x17_mem_scratch hb hpb₁ hscr₁) ?_
  rintro s₂ ⟨hrb₂, hx₂, _, hdmem₂, hst₂, hfr₂, hscr₂, _⟩
  have hra₂ : (s₂.regs.getXReg ra).toBitVec.setWidth n₁ = va := by
    have hx := hx₂ ra hneA; simpa [hx] using hra₁
  exact ⟨hra₂, hrb₂, hneA, hneB, hdmem₂.trans hdmem₁, hst₂.trans hst₁,
    armFrame_scratch2 hfr₁ hfr₂, hscr₂,
    fun hpaReg => (hx₂ .X16 (by decide)).trans (by rw [hpa_eq₁ hpaReg])⟩

theorem armArgs2_wp [Host] {n₁ n₂ : Nat} (hn₁ : n₁ ≤ 64) (hn₂ : n₂ ≤ 64)
    {pa : PArg Reg Empty ArmCond (.bits n₁)} {pb : PArg Reg Empty ArmCond (.bits n₂)}
    {va : BitVec n₁} {vb : BitVec n₂} {s : MachineData}
    {ca cb : List Instr} {ra rb : XReg}
    (ha : armArgInIns .X16 pa = some (ca, ra)) (hb : armArgInIns .X17 pb = some (cb, rb))
    (hpa : armMach.PArgHolds s (.bits n₁) pa va) (hpb : armMach.PArgHolds s (.bits n₂) pb vb)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch) :
    _root_.Program.wp (emitClean (ca ++ cb)) (fun s' =>
      (s'.regs.getXReg ra).toBitVec.setWidth n₁ = va ∧
      (s'.regs.getXReg rb).toBitVec.setWidth n₂ = vb ∧
      ra ≠ .X17 ∧ rb ≠ .X16 ∧
      s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' armScratch [] maskNone) (fun _ _ => False) s := by
  obtain ⟨⟨ca', ra', sc1⟩, ha', haEq⟩ := Option.map_eq_some_iff.mp ha
  cases haEq
  obtain ⟨⟨cb', rb', sc2⟩, hb', hbEq⟩ := Option.map_eq_some_iff.mp hb
  cases hbEq
  have hb' : ∃ sc2', armArgInScr sc1 .X17 pb = some (cb, rb, sc2') := by
    have hsc16 : ∀ p ∈ sc1, p.1 = .reg .X16 := by
      cases pa with
      | vec vr => exact vr.elim
      | gpr r => cases r with | SP => simp [armArgInScr] at ha' | reg x =>
        simp [armArgInScr] at ha'; rcases ha' with ⟨_, _, rfl⟩; simp
      | imm c =>
        simp only [armArgInScr, armMovImmScr, armHasScr, List.any_nil, Bool.false_eq_true,
          ↓reduceIte, Option.some.injEq, Prod.mk.injEq, armSetScr, armKillScr,
          List.filter_nil] at ha'
        rcases ha' with ⟨_, _, rfl⟩; simp
    have hnhas : ∀ c64, armHasScr sc1 .X17 c64 = false := fun c64 => by
      rw [Bool.eq_false_iff]; intro h; simp only [armHasScr, List.any_eq_true] at h
      rcases h with ⟨p, hm, hp⟩
      have h16 := hsc16 p hm
      have hne : (p.1 == XRegOrSp.reg .X17) = false := by rw [h16]; rfl
      simp only [hne, Bool.false_and] at hp
      cases hp
    cases pb with
    | vec vr => exact vr.elim
    | gpr r => cases r with
      | SP => simp [armArgInScr] at hb'
      | reg x =>
        simp [armArgInScr] at hb'; rcases hb' with ⟨rfl, rfl, rfl⟩
        exact ⟨sc1, rfl⟩
    | imm c =>
      simp only [armArgInScr, armMovImmScr, armHasScr, List.any_nil, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hb'
      rcases hb' with ⟨rfl, rfl, _⟩
      exact ⟨armSetScr sc1 .X17 (c.setWidth 64), by simp [armArgInScr, armMovImmScr, hnhas]⟩
  obtain ⟨sc2', hb''⟩ := hb'
  exact armWp_mono (armArgs2Scr_wp hn₁ hn₂ ha' hb'' hpa hpb hga hgb (scrOk_nil s))
    fun _ ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem armBoolArgIn_wp [Host] {tmp : XReg} {pa : PArg Reg Empty ArmCond .bool}
    {b : Bool} {s : MachineData} {ca : List Instr} {ra : XReg}
    (ha : armBoolArgInIns tmp pa = some (ca, ra)) (hp : armMach.PArgHolds s .bool pa b) :
    _root_.Program.wp (emitClean ca) (fun s' =>
      (s'.regs.getXReg ra).toBitVec.setWidth 8 = BitVec.ofNat 8 b.toNat ∧
      s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg tmp] [] maskNone) (fun _ _ => False) s := by
  cases pa with
  | vec vr => exact vr.elim
  | gpr r =>
    cases r with
    | SP => simp [armBoolArgInIns] at ha
    | reg x =>
      simp only [armBoolArgInIns, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      refine armWp_nil ⟨?_, rfl, rfl,
        Machine.Frame.refl (M := armMach) armCondReads s [.reg tmp] [] maskNone⟩
      simpa [Machine.PArgHolds, GprHolds, armMach, get_reg] using hp
  | imm cv =>
    simp only [armBoolArgInIns, Option.some.injEq, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, rfl⟩
    simp only [Machine.PArgHolds] at hp
    subst hp
    refine armWp_mono (armMovImm_wp tmp (BitVec.ofNat 64 cv.toNat) s) ?_
    rintro s' rfl
    refine ⟨?_, rfl, rfl, frame_wr tmp _ List.mem_cons_self maskNone⟩
    rw [← get_reg, get_wr_same]
    cases cv <;> rfl
  | flag cond =>
    simp only [armBoolArgInIns, Option.some.injEq, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, rfl⟩
    simp only [Machine.PArgHolds] at hp
    simp only [emitClean_cons, emitClean_nil]
    refine armWp_mono (armCset64_wp tmp cond s) ?_
    rintro s' rfl
    refine ⟨?_, rfl, rfl, frame_wr tmp _ List.mem_cons_self maskNone⟩
    rw [← get_reg, get_wr_same, hp]
    cases b <;> rfl

/-! ## 3. Non-`op` `GprTarget` specs
    (`clearFlags`, `mov`, `movi`, `setcc`, `jmp`, `jcc`, `jnzGpr`, `load`, `store`) -/

theorem armClearFlags_spec {h : Host} {k : Nat} {s : MachineData} {post : MachineState → Prop} :
    armMach.FallsTo armCondReads h k armClearFlags armScratch [] FlagMask.all s
      (fun s' => (∀ c ∈ armZeroFlags, armMach.evalCond s' c = false) ∧ s'.dmem = s.dmem) post := by
  letI := h
  refine armFallsTo_of_wp (armWp_mono (armDirFallsTo_wp (by
    intro _ p next jmp P hk
    simp only [t_step_simp, Reg64s.setRegOrZr_xzr]
    exact hk _ rfl)) ?_)
  rintro s' rfl
  refine ⟨⟨?_, rfl⟩, armFrame_upd_regs (fun _ _ => rfl) (Or.inl rfl)⟩
  intro c hc
  simp only [armZeroFlags, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp [ArmCond.interp, ArmCond.toKraken,
    StatusFlags.adds, StatusFlags.from_result, BitVec.unsigned, BitVec.signed]

theorem armMov_spec {h : Host} {k : Nat} {rd rs : Reg} {s : MachineData}
    {post : MachineState → Prop} :
    armMach.FallsTo armCondReads h k (armMov rd rs) [rd] [] FlagMask.none s
      (fun s' => armMach.getGpr s' rd = armMach.getGpr s rs ∧ s'.dmem = s.dmem) post := by
  letI := h
  cases rd with
  | reg xd =>
    cases rs with
    | reg xs =>
      refine armFallsTo_of_wp (armWp_mono (armDirFallsTo_wp (by
        intro _ p next jmp P hk
        simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero,
          BitVec.shiftLeft_zero, BitVec.zero_or, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
        exact hk _ rfl)) ?_)
      rintro s' rfl
      refine ⟨⟨?_, rfl⟩, frame_wr xd _ List.mem_cons_self FlagMask.none⟩
      exact get_wr_same s xd _
    | SP =>
      refine armFallsTo_of_wp (armWp_mono (armDirFallsTo_wp (by
        intro _ p next jmp P hk
        simp only [t_step_simp, imm0, Int64.toInt_zero]
        rw [show BitVec.ofInt RegWidth.W64.bits 0 = 0#64 from rfl, BitVec.add_zero]
        exact hk _ rfl)) ?_)
      rintro s' rfl
      refine ⟨⟨?_, rfl⟩, armFrame_status_eq (fun r hr => ?_) rfl⟩
      · simp [get_reg, get_sp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Reg64s.getRegOrSp_sp64]
      · have hne : r ≠ .reg xd := fun e => hr (e ▸ List.mem_cons_self)
        cases r with
        | SP => simp [get_sp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64]
        | reg xr =>
          have hx : xd ≠ xr := fun e => hne (congrArg XRegOrSp.reg e.symm)
          simp [get_reg, Reg64s.setRegOrSp, Reg64s.setRegOrSp64, hx]
  | SP =>
    refine armFallsTo_of_wp (armWp_mono (armDirFallsTo_wp (by
      intro _ p next jmp P hk
      simp only [t_step_simp, imm0, Int64.toInt_zero]
      rw [show BitVec.ofInt RegWidth.W64.bits 0 = 0#64 from rfl, BitVec.add_zero]
      exact hk _ rfl)) ?_)
    rintro s' rfl
    refine ⟨⟨?_, rfl⟩, armFrame_status_eq (fun r hr => ?_) rfl⟩
    · cases rs <;>
        simp [get_reg, get_sp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64,
          Reg64s.getRegOrSp_reg64, Reg64s.getRegOrSp_sp64]
    · have hne : r ≠ .SP := fun e => hr (e ▸ List.mem_cons_self)
      cases r with
      | SP => exact absurd rfl hne
      | reg xr => rfl

theorem armMovi_spec {h : Host} {k : Nat} {rd : Reg} {c : BitVec 64} {s : MachineData}
    {post : MachineState → Prop} :
    armMach.FallsTo armCondReads h k (armMovi rd c) (rd :: armScratch) [] FlagMask.none s
      (fun s' => armMach.getGpr s' rd = c ∧ s'.dmem = s.dmem) post := by
  letI := h
  refine armFallsTo_of_wp ?_
  cases rd with
  | reg d =>
    refine armWp_mono (armMovImm_wp d c s) ?_
    rintro s' rfl
    exact ⟨⟨get_wr_same s d c, rfl⟩, frame_wr d c List.mem_cons_self FlagMask.none⟩
  | SP =>
    dsimp only [armMovi, armMoviIns]
    rw [emitClean_append, emitClean_cons, emitClean_nil]
    refine armWp_append (armMovImm_wp .X16 c s) ?_
    rintro s₁ rfl
    refine armWp_mono (armMovToSp_wp .X16 (wr s .X16 c)) ?_
    rintro s' rfl
    refine ⟨⟨by simp [get_sp, get_wr_same], rfl⟩, armFrame_status_eq (fun r hr => ?_) rfl⟩
    simp only [List.mem_cons, armScratch, List.not_mem_nil, or_false, not_or] at hr
    cases r with
    | SP => exact absurd rfl hr.1
    | reg xr =>
      have hx : .X16 ≠ xr := fun e => hr.2.1 (congrArg XRegOrSp.reg e.symm)
      simp only [get_reg]
      exact congrArg UInt64.toBitVec (Reg64s.getXReg_setXReg_of_ne s.regs .X16 xr c hx)

theorem armSetcc_spec {h : Host} {k : Nat} {rd : Reg} {c : ArmCond} {s : MachineData}
    {post : MachineState → Prop} (_ : rd ∉ armScratch) :
    armMach.FallsTo armCondReads h k (armSetcc rd c) (rd :: armScratch) [] FlagMask.none s
      (fun s' => GprHolds (armMach.getGpr s' rd) .bool (armMach.evalCond s c) ∧ s'.dmem = s.dmem)
      post := by
  letI := h
  refine armFallsTo_of_wp ?_
  cases rd with
  | reg d =>
    refine armWp_mono (armCset64_wp d c s) ?_
    rintro s' rfl
    refine ⟨⟨?_, rfl⟩, frame_wr d _ List.mem_cons_self FlagMask.none⟩
    dsimp only [armMach]
    rw [get_wr_same]
    cases c.interp s.status <;> rfl
  | SP =>
    refine armWp_cons (armCset64_wp .X16 c s) ?_
    rintro s₁ rfl
    refine armWp_mono (armMovToSp_wp .X16 (wr s .X16 _)) ?_
    rintro s' rfl
    refine ⟨⟨?_, rfl⟩, armFrame_status_eq (fun r hr => ?_) rfl⟩
    · simp only [get_sp, get_wr_same, GprHolds]
      cases c.interp s.status <;> rfl
    · simp only [List.mem_cons, armScratch, List.not_mem_nil, or_false, not_or] at hr
      cases r with
      | SP => exact absurd rfl hr.1
      | reg xr =>
        have hx : .X16 ≠ xr := fun e => hr.2.1 (congrArg XRegOrSp.reg e.symm)
        simp only [get_reg]
        exact congrArg UInt64.toBitVec (Reg64s.getXReg_setXReg_of_ne s.regs .X16 xr _ hx)

theorem armJmp_spec {h : Host} {k j : Nat} {l : Sym} {s : MachineData}
    {post : MachineState → Prop}
    (hc : (armJmp l).IsInfixAt (armMach.prog h) k)
    (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] FlagMask.none →
      s'.dmem = s.dmem → armMach.Run h j s' post) :
    armMach.Run h k s post := by
  letI := h
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  simp only [t_step_simp]
  have hl' : Labels.label! l = Host.addrOf j := hl
  rw [hl']
  exact hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] FlagMask.none) rfl

theorem armJcc_spec {h : Host} {k j : Nat} {c : ArmCond} {l : Sym} {s : MachineData}
    {post : MachineState → Prop}
    (hc : (armJcc c l).IsInfixAt (armMach.prog h) k)
    (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] FlagMask.none →
      s'.dmem = s.dmem →
      (armMach.evalCond s c = true → armMach.Run h j s' post) ∧
      (armMach.evalCond s c = false → armMach.Run h (k + (armJcc c l).length) s' post)) :
    armMach.Run h k s post := by
  letI := h
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  simp only [t_step_simp]
  have hrun := hk s
    (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] FlagMask.none) rfl
  have hl' : Labels.label! l = Host.addrOf j := hl
  cases hev : c.interp s.status
  · simp only [hev, Bool.false_eq_true, ↓reduceIte, Effects.All]
    exact hrun.2 hev
  · simp only [hev, ↓reduceIte, Effects.All]
    rw [hl']
    exact hrun.1 hev

private theorem bool_getLsbD_zero {v : BitVec 64} {b : Bool}
    (hb : GprHolds v .bool b) : (v.setWidth 32).getLsbD 0 = b := by
  simp only [GprHolds] at hb
  have h0 : (v.setWidth 32).getLsbD 0 = (v.setWidth 8).getLsbD 0 := by simp
  rw [h0, hb]
  cases b <;> decide

theorem armJnzGpr_spec {h : Host} {k j : Nat} {r : Reg} {l : Sym} {b : Bool} {s : MachineData}
    {post : MachineState → Prop}
    (hc : (armJnzGpr r l).1.IsInfixAt (armMach.prog h) k)
    (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (_ : r ∉ armScratch) (hb : GprHolds (armMach.getGpr s r) .bool b)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] (armJnzGpr r l).2 →
      s'.dmem = s.dmem →
      (b = true → armMach.Run h j s' post) ∧
      (b = false → armMach.Run h (k + (armJnzGpr r l).1.length) s' post)) :
    armMach.Run h k s post := by
  letI := h
  have hl' : Labels.label! l = Host.addrOf j := hl
  cases r with
  | reg x =>
    refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
    simp only [t_step_simp]
    have hbit : ((s.regs.getXReg x).toBitVec.setWidth 32).getLsbD 0 = b :=
      bool_getLsbD_zero (by simpa [armMach, get_reg] using hb)
    have hrun := hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
    cases b
    · simp only [hbit]; exact hrun.2 rfl
    · simp only [hbit]; rw [hl']; exact hrun.1 rfl
  | SP =>
    dsimp only [armJnzGpr, armJnzGprIns] at hc
    simp only [emitClean_cons, emitClean_nil] at hc
    rw [show [armMovToX .X16 .SP, ins (.TBNZ (zr .X16 .W32) 0 (.label l))] =
      [armMovToX .X16 .SP] ++ [ins (.TBNZ (zr .X16 .W32) 0 (.label l))] from rfl] at hc
    have hpair := hc.append
    have hrun1 : @Program.wp h [armMovToX .X16 .SP] (fun s' => s' = wr s .X16 (get s .SP))
        (fun _ _ => False) s := armMovToX_wp .X16 .SP s
    refine eventually_trans _ _ _ _ (hrun1 k hpair.1) ?_
    rintro ⟨s₁, a⟩ (⟨ha, rfl⟩ | hf)
    · dsimp only at ha; subst ha
      refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hpair.2) ?_
      simp only [t_step_simp]
      have hbit :
          (((wr s .X16 (get s .SP)).regs.getXReg .X16).toBitVec.setWidth 32).getLsbD 0 = b := by
        rw [← get_reg, get_wr_same]; exact bool_getLsbD_zero hb
      have hfr : armMach.Frame armCondReads s (wr s .X16 (get s .SP)) armScratch []
          (armJnzGpr .SP l).2 :=
        frame_wr .X16 (get s .SP) List.mem_cons_self maskNone
      have hrun := hk _ hfr rfl
      dsimp only [armMach, Machine.Run, armJnzGpr, List.length_cons, List.length_nil] at hrun
      cases b
      · simp only [hbit]
        exact hrun.2 rfl
      · simp only [hbit]; rw [hl']; exact hrun.1 rfl
    · exact False.elim hf

private theorem armAtDisp_eval [Labels] (s : MachineData) (rb : XReg) (disp : Int64)
    (p : Std.Rco Int64) :
    (armAtDisp rb disp).eval s p = ((s.regs.getXReg rb).toBitVec + disp.toBitVec, s) := by
  simp only [AddrExpr.eval, ConstExpr.interp!, Reg64s.getRegOrSp_reg64, BitVec.signed,
    BitVec.ofInt_add]
  rw [← Int64.toInt_toBitVec]
  simp

private theorem armAtIdx_eval [Labels] (s : MachineData) (rb idx : XReg) (p : Std.Rco Int64) :
    (armAtIdx rb idx).eval s p =
      ((s.regs.getXReg rb).toBitVec + (s.regs.getXReg idx).toBitVec, s) := by
  simp only [AddrExpr.eval, MemExtRegExpr.interp, BitVec.apply_mem_extend,
    Reg64s.getRegOrSp_reg64, Reg64s.getRegOrZr64, RegOrZr.base, BitVec.signed]
  exact congrArg (·, s) (ofInt_toInt_add_toNat _ _)

private theorem armAtReg_eval [Labels] (s : MachineData) (rb : XReg) (p : Std.Rco Int64) :
    (atReg rb).eval s p = ((s.regs.getXReg rb).toBitVec, s) := by
  simp only [AddrExpr.eval, ConstExpr.interp!, Int64.toInt_zero, Reg64s.getRegOrSp_reg64,
    BitVec.signed, Int.add_zero, BitVec.ofInt_toInt]

theorem armAtIdxExtScale_eval [Labels] (zextIdx : Bool) (s : MachineData)
    (rb ri : XReg) {scale : Nat} {sc : AddrScale} {amt : MemExtendAmount}
    (hamt : armMemExtendAmount scale sc = some amt) (p : Std.Rco Int64) :
    (armAtIdxExtScale zextIdx rb ri amt).eval s p =
      ((s.regs.getXReg rb).toBitVec +
        ((if zextIdx then ((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64
          else (s.regs.getXReg ri).toBitVec) <<< sc.shift), s) := by
  have hsh0 : ∀ rbv riv : BitVec 64,
      BitVec.ofInt 64 (rbv.signed + riv.unsigned) = rbv + riv := by
    intro rbv riv
    rw [BitVec.signed, BitVec.unsigned, BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_natCast]
    congr 1
    apply BitVec.eq_of_toNat_eq; simp
  have hsh : ∀ (k : Nat) (rbv riv : BitVec 64),
      BitVec.ofInt 64 (rbv.signed + (riv.unsigned <<< k)) = rbv + (riv <<< k) := by
    intro k rbv riv
    rw [BitVec.signed, BitVec.unsigned, BitVec.ofInt_add, BitVec.ofInt_toInt]
    congr 1
  cases zextIdx <;> cases sc <;> simp only [armMemExtendAmount] at hamt <;>
    (try split at hamt) <;> cases hamt <;>
    (simp only [AddrExpr.eval, MemExtRegExpr.interp, BitVec.apply_mem_extend,
       Reg64s.getRegOrSp_reg64, Reg64s.getRegOrZr64, RegOrZr.base, AddrScale.shift,
       Bool.false_eq_true, ite_false, BitVec.shiftLeft_zero, bv64_take32_unsigned];
     congr 1; first | exact hsh0 _ _ | exact hsh _ _ _)

/-- Shift amount `0..4` of an `ExtendAmount`. -/
@[expose]
def armExtendAmountToNat : ExtendAmount → Nat
  | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3 | .E4 => 4

theorem armAddUxtwDir_wp [Host] (d rb ri : XReg) (amt : ExtendAmount) (s : MachineData) :
    _root_.Program.wp [.instr (armAddUxtwI (.reg d) (.reg rb) ri amt)]
      (fun s' => s' = wr s d
        ((s.regs.getXReg rb).toBitVec +
          (((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<<
            armExtendAmountToNat amt)))
      (fun _ _ => False) s := by
  have hsh0 : ∀ riv : BitVec 64, BitVec.ofInt 64 riv.unsigned = riv := fun riv => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.unsigned]
  have hsh : ∀ (k : Nat) (riv : BitVec 64),
      BitVec.ofInt 64 (riv.unsigned <<< k) = riv <<< k := by
    intro k riv
    rw [BitVec.unsigned, ← Int.natCast_shiftLeft, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft]
  refine armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases amt <;>
      (simp only [t_step_simp, ExtRegExpr.interp, BitVec.apply_extend,
         Reg64s.getRegOrSp_reg64, Reg64s.getRegOrZr64, RegOrZr.base,
         Reg64s.setRegOrSp, Reg64s.setRegOrSp64, RegWidth.bits, MemWidth.bits];
       refine hk _ ?_;
       simp [bv64_take32_unsigned, hsh, hsh0, armExtendAmountToNat])

theorem scrAddrOk_of_keeps {sa : Option (ScrAddr Reg)} {s s' : MachineData}
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hk16 : armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16))
    (hkNon : ∀ r, r ∉ armScratch → armMach.getGpr s' r = armMach.getGpr s r) :
    ScrAddrOk armMach armScratch (some (.reg .X16)) sa s' := by
  cases sa with
  | none => trivial
  | some a =>
    rcases hsa with ⟨sr, hsr, hmem, hregs, heval⟩
    cases hsr
    refine ⟨.reg .X16, rfl, hmem, hregs, ?_⟩
    change get s' (.reg .X16) = ScrAddr.eval (get s') a
    change get s' (.reg .X16) = get s (.reg .X16) at hk16
    change get s (.reg .X16) = ScrAddr.eval (get s) a at heval
    rw [hk16, heval]
    cases a with
    | baseDisp b d =>
      simp only [ScrAddr.eval, ScrAddr.regs, List.mem_singleton] at hregs ⊢
      have hk := hkNon b (hregs b rfl)
      change get s' b = get s b at hk; rw [hk]
    | idxShift z b i sc =>
      have hkb := hkNon b (hregs b (by simp [ScrAddr.regs]))
      have hki := hkNon i (hregs i (by simp [ScrAddr.regs]))
      change get s' b = get s b at hkb; change get s' i = get s i at hki
      cases z <;> simp only [ScrAddr.eval, hkb, hki]

theorem scrAddrOk_kill_reg {rd : Reg} {sa : Option (ScrAddr Reg)} {s s' : MachineData}
    (_hrd : rd ∉ armScratch)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s)
    (hk16 : armMach.getGpr s' (.reg .X16) = armMach.getGpr s (.reg .X16))
    (hkOther : ∀ r, r ∉ armScratch → r ≠ rd → armMach.getGpr s' r = armMach.getGpr s r) :
    ScrAddrOk armMach armScratch (some (.reg .X16)) (killScrAddr [rd] sa) s' := by
  cases sa with
  | none => trivial
  | some a =>
    rcases hsa with ⟨sr, hsr, hmem, hregs, heval⟩; cases hsr
    cases a with
    | baseDisp b d =>
      dsimp only [killScrAddr]
      split
      · trivial
      · rename_i h
        have hnc : b ≠ rd := fun e => by
          subst e; exact h (by cases b with | SP => rfl | reg x => cases x <;> rfl)
        refine ⟨.reg .X16, rfl, hmem, hregs, ?_⟩
        simp only [ScrAddr.regs, List.mem_singleton] at hregs
        have hkb := hkOther b (by simpa using hregs b rfl) hnc
        change get s' (.reg .X16) = get s' b + d
        change get s' (.reg .X16) = get s (.reg .X16) at hk16
        change get s (.reg .X16) = get s b + d at heval
        change get s' b = get s b at hkb
        rw [hk16, heval, hkb]
    | idxShift z b i sc =>
      dsimp only [killScrAddr]
      split
      · trivial
      · rename_i h
        simp only [Bool.or_eq_true, not_or] at h
        have hnb : b ≠ rd := fun e => by
          subst e; exact h.1 (by cases b with | SP => rfl | reg x => cases x <;> rfl)
        have hni : i ≠ rd := fun e => by
          subst e; exact h.2 (by cases i with | SP => rfl | reg x => cases x <;> rfl)
        refine ⟨.reg .X16, rfl, hmem, hregs, ?_⟩
        simp only [ScrAddr.regs, List.mem_cons, List.not_mem_nil, or_false] at hregs
        have hkb := hkOther b (by simpa using hregs b (Or.inl rfl)) hnb
        have hki := hkOther i (by simpa using hregs i (Or.inr rfl)) hni
        change get s' (.reg .X16) = ScrAddr.eval (get s') (.idxShift z b i sc)
        change get s' (.reg .X16) = get s (.reg .X16) at hk16
        change get s (.reg .X16) = ScrAddr.eval (get s) (.idxShift z b i sc) at heval
        change get s' b = get s b at hkb; change get s' i = get s i at hki
        rw [hk16, heval]; cases z <;> simp [ScrAddr.eval, hkb, hki]

private theorem armAddIdxShift_wp [Host] (zextIdx : Bool) (rb ri : XReg)
    (sc : AddrScale) (s : MachineData) :
    _root_.Program.wp (emitClean [armAddIdxShiftI zextIdx .X16 rb ri sc])
      (fun s' => s' = wr s .X16 ((ScrAddr.idxShift zextIdx (.reg rb) (.reg ri) sc).eval (get s)))
      (fun _ _ => False) s := by
  cases zextIdx
  · simp only [armAddIdxShiftI, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      rw [show (Int64.ofNat sc.shift).toInt.toNat = sc.shift by cases sc <;> decide]
      exact hk _ rfl
  · simp only [armAddIdxShiftI, ↓reduceIte, emitClean_cons, emitClean_nil]
    refine armWp_mono (armAddUxtwDir_wp .X16 rb ri (armExtendAmount sc) s) ?_
    rintro s' rfl
    have hsc : armExtendAmountToNat (armExtendAmount sc) = sc.shift := by cases sc <;> rfl
    rw [hsc]; rfl

private theorem armSetupAddr_addImm12_wp [Host] (rb : XReg) (disp : Int64) {addIns : Instr}
    (hadd : armAddSubImmI? false .W64 .X16 rb disp.toBitVec = some addIns) (s : MachineData) :
    _root_.Program.wp (emitClean [addIns])
      (fun s' => s' = wr s .X16 ((s.regs.getXReg rb).toBitVec + disp.toBitVec))
      (fun _ _ => False) s := by
  dsimp only [armAddSubImmI?] at hadd
  cases h1 : armImm12? disp.toBitVec with
  | some ei =>
    simp only [h1, Option.some.injEq] at hadd; subst hadd
    simp only [emitClean_cons, emitClean_nil]
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      have himm := armImm12_some (by decide : 64 ≤ 64) h1 .W64 p s.regs
      dsimp only [ExtOrImmReg.interp] at himm
      simp only [↓reduceIte, Bool.false_eq_true, t_step_simp, Reg64s.setRegOrSp_reg64,
        Reg64s.getRegOrSp_reg64] at himm ⊢
      rw [himm]; simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      exact hk _ rfl
  | none =>
    cases h2 : armImm12? (-disp.toBitVec) with
    | none => simp [h1, h2] at hadd
    | some ei =>
      simp only [h1, h2, Option.some.injEq] at hadd; subst hadd
      simp only [emitClean_cons, emitClean_nil]
      exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
        have himm := armImm12_some (by decide : 64 ≤ 64) h2 .W64 p s.regs
        dsimp only [ExtOrImmReg.interp] at himm
        simp only [↓reduceIte, Bool.false_eq_true, t_step_simp, Reg64s.setRegOrSp_reg64,
          Reg64s.getRegOrSp_reg64] at himm ⊢
        rw [himm]; simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq, BitVec.sub_neg]
        exact hk _ rfl

theorem armSetupIdxDispAddrScr_wp [Host] (scr : List (Reg × BitVec 64))
    (sa : Option (ScrAddr Reg)) (zextIdx : Bool) (scale : Nat) (rb ri : XReg)
    (sc : AddrScale) (disp : Int64) (s : MachineData) (hri16 : ri ≠ .X16)
    (hva : armAddrIdxValid scale sc disp = true)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s) :
    let (setup, addr, scr', sa') := armSetupIdxDispAddrScr scr sa zextIdx scale rb ri sc disp
    (∃ rx, addr.base = .low (.reg rx) .W64) ∧
    _root_.Program.wp (emitClean setup) (fun s' =>
      (∀ [Labels] p, addr.eval s' p =
        ((s.regs.getXReg rb).toBitVec +
          ((if zextIdx then ((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64
            else (s.regs.getXReg ri).toBitVec) <<< sc.shift) + disp.toBitVec, s')) ∧
      (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg .X16] [] maskNone ∧
      ScrOk armMach armScratch scr' s' ∧
      (XRegOrSp.reg rb ∉ armScratch → XRegOrSp.reg ri ∉ armScratch →
        ScrAddrOk armMach armScratch (some (.reg .X16)) sa' s')) (fun _ _ => False) s := by
  dsimp only [armSetupIdxDispAddrScr]
  let key : ScrAddr Reg := .idxShift zextIdx (.reg rb) (.reg ri) sc
  by_cases hdisp0 : disp == 0
  · by_cases hsaEq : (sa == some key) = true
    · have hsaEq' : (sa == some (.idxShift zextIdx (.reg rb) (.reg ri) sc)) = true := hsaEq
      simp only [hdisp0, hsaEq', Bool.and_true, ↓reduceIte]
      have hd0 : disp.toBitVec = 0#64 := by have := beq_iff_eq.mp hdisp0; subst this; rfl
      have hsa' := beq_iff_eq.mp hsaEq; subst hsa'
      rcases hsa with ⟨sr, hsr, hmem, hregs, heval⟩; cases hsr
      have h16 : (s.regs.getXReg .X16).toBitVec = key.eval (armMach.getGpr s) := heval
      refine ⟨⟨.X16, rfl⟩, armWp_nil ⟨?_, fun _ _ => rfl, rfl, rfl, rfl,
        Machine.Frame.refl (M := armMach) armCondReads s [.reg .X16] [] maskNone, hscr,
        fun _ _ => ⟨.reg .X16, rfl, hmem, hregs, heval⟩⟩⟩
      intro _ p
      have h0 : (0 : Int64).toBitVec = 0#64 := rfl
      rw [armAtDisp_eval, h16, h0, hd0, BitVec.add_zero, BitVec.add_zero]
      cases zextIdx <;> simp [key, ScrAddr.eval, get_reg]
    · have hsaF : (sa == some (.idxShift zextIdx (.reg rb) (.reg ri) sc)) = false :=
        Bool.eq_false_iff.mpr hsaEq
      simp only [hdisp0, hsaF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      cases hamt : armMemExtendAmount scale sc with
      | none =>
        dsimp only [armAddrIdxValid] at hva
        rw [beq_iff_eq] at hdisp0; subst hdisp0; simp [hamt] at hva
      | some amt =>
        have hd0 : disp.toBitVec = 0#64 := by have := beq_iff_eq.mp hdisp0; subst this; rfl
        refine ⟨⟨rb, rfl⟩, armWp_nil ⟨?_, fun _ _ => rfl, rfl, rfl, rfl,
          Machine.Frame.refl (M := armMach) armCondReads s [.reg .X16] [] maskNone,
          hscr, fun _ _ => hsa⟩⟩
        intro _ p; rw [armAtIdxExtScale_eval zextIdx s rb ri hamt p, hd0, BitVec.add_zero]
  · have hdisp0F : (disp == 0) = false := Bool.eq_false_iff.mpr hdisp0
    simp only [hdisp0F, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hfit : armFitsScaledOff scale disp = true
    · simp only [hfit, ↓reduceIte]
      by_cases hsaEq : (sa == some key) = true
      · have hsaEq' : (sa == some (.idxShift zextIdx (.reg rb) (.reg ri) sc)) = true := hsaEq
        simp only [hsaEq', ↓reduceIte]
        have hsa' := beq_iff_eq.mp hsaEq; subst hsa'
        rcases hsa with ⟨sr, hsr, hmem, hregs, heval⟩; cases hsr
        have h16 : (s.regs.getXReg .X16).toBitVec = key.eval (armMach.getGpr s) := heval
        refine ⟨⟨.X16, rfl⟩, armWp_nil ⟨?_, fun _ _ => rfl, rfl, rfl, rfl,
          Machine.Frame.refl (M := armMach) armCondReads s [.reg .X16] [] maskNone, hscr,
          fun _ _ => ⟨.reg .X16, rfl, hmem, hregs, heval⟩⟩⟩
        intro _ p; rw [armAtDisp_eval, h16]; cases zextIdx <;> simp [key, ScrAddr.eval, get_reg]
      · have hsaNe : (sa == some (.idxShift zextIdx (.reg rb) (.reg ri) sc)) = false :=
          Bool.eq_false_iff.mpr hsaEq
        simp only [hsaNe, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨.X16, rfl⟩, armWp_mono (armAddIdxShift_wp zextIdx rb ri sc s) ?_⟩
        rintro s' rfl
        have hx : ∀ x, x ≠ .X16 →
            (wr s .X16 (key.eval (get s))).regs.getXReg x = s.regs.getXReg x :=
          fun x hx => Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm
        refine ⟨fun {_} p => ?_, hx, rfl, rfl, rfl,
          frame_wr .X16 _ List.mem_cons_self maskNone, scrOk_wr_kill hscr, fun hrb hri => ?_⟩
        · rw [armAtDisp_eval]
          simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec]
          cases zextIdx <;> simp [ScrAddr.eval, get_reg]
        · have hrb16 : rb ≠ .X16 := (xreg_ne_scratch_of_not_mem hrb).1
          have hkb : get (wr s .X16 (key.eval (get s))) (.reg rb) = get s (.reg rb) :=
            congrArg UInt64.toBitVec (hx rb hrb16)
          have hki : get (wr s .X16 (key.eval (get s))) (.reg ri) = get s (.reg ri) :=
            congrArg UInt64.toBitVec (hx ri hri16)
          refine ⟨.reg .X16, rfl, x16_mem_scratch, fun r hr => ?_, ?_⟩
          · simp only [ScrAddr.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> assumption
          · change get (wr s .X16 (key.eval (get s))) (.reg .X16) =
              key.eval (get (wr s .X16 (key.eval (get s))))
            rw [get_wr_same]
            cases zextIdx <;> (dsimp only [key, ScrAddr.eval] at hkb hki ⊢; rw [hkb, hki])
    · have hfitF : armFitsScaledOff scale disp = false := Bool.eq_false_iff.mpr hfit
      simp only [hfitF, Bool.false_eq_true, ↓reduceIte]
      have hboth : (armMemExtendAmount scale sc).isSome = true ∧
          ((armImm12? disp.toBitVec).isSome = true ∨
            (armImm12? (-disp.toBitVec)).isSome = true) := by
        dsimp only [armAddrIdxValid] at hva
        simpa [bne, hdisp0, hfitF, Bool.and_eq_true, Bool.or_eq_true] using hva
      obtain ⟨amt, hamt⟩ := Option.isSome_iff_exists.mp hboth.1
      have hadd : ∃ addIns,
          armAddSubImmI? false .W64 .X16 rb disp.toBitVec = some addIns := by
        dsimp only [armAddSubImmI?]
        rcases hboth.2 with h1 | h2
        · obtain ⟨ei, hei⟩ := Option.isSome_iff_exists.mp h1; simp [hei]
        · obtain ⟨ei, hei⟩ := Option.isSome_iff_exists.mp h2
          cases h1 : armImm12? disp.toBitVec <;> simp [hei]
      obtain ⟨addIns, hadd⟩ := hadd
      simp only [hamt, hadd]
      let key : ScrAddr Reg := .baseDisp (.reg rb) disp.toBitVec
      by_cases hsaEq : (sa == some key) = true
      · have hsaEq' : (sa == some (.baseDisp (.reg rb) disp.toBitVec)) = true := hsaEq
        simp only [hsaEq', ↓reduceIte]
        have hsa' := beq_iff_eq.mp hsaEq; subst hsa'
        rcases hsa with ⟨sr, hsr, hmem, hregs, heval⟩; cases hsr
        have h16 : (s.regs.getXReg .X16).toBitVec = key.eval (armMach.getGpr s) := heval
        refine ⟨⟨.X16, rfl⟩, armWp_nil ⟨?_, fun _ _ => rfl, rfl, rfl, rfl,
          Machine.Frame.refl (M := armMach) armCondReads s [.reg .X16] [] maskNone, hscr,
          fun _ _ => ⟨.reg .X16, rfl, hmem, hregs, heval⟩⟩⟩
        intro _ p; rw [armAtIdxExtScale_eval zextIdx s .X16 ri hamt p, h16]
        simp only [key, ScrAddr.eval, get_reg]
        rw [BitVec.add_assoc, BitVec.add_comm disp.toBitVec, ← BitVec.add_assoc]
      · have hsaNe : (sa == some (.baseDisp (.reg rb) disp.toBitVec)) = false :=
          Bool.eq_false_iff.mpr hsaEq
        simp only [hsaNe, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨.X16, rfl⟩, armWp_mono (armSetupAddr_addImm12_wp rb disp hadd s) ?_⟩
        rintro s' rfl
        have hx : ∀ x, x ≠ .X16 →
            (wr s .X16 (key.eval (get s))).regs.getXReg x = s.regs.getXReg x :=
          fun x hx => Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm
        refine ⟨fun {_} p => ?_, hx, rfl, rfl, rfl,
          frame_wr .X16 _ List.mem_cons_self maskNone, scrOk_wr_kill hscr, fun hrb _ => ?_⟩
        · rw [armAtIdxExtScale_eval zextIdx _ .X16 ri hamt p]
          have hki := congrArg UInt64.toBitVec (hx ri hri16)
          simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, key, ScrAddr.eval,
            get_reg] at hki ⊢
          rw [hki, BitVec.add_assoc, BitVec.add_comm disp.toBitVec, ← BitVec.add_assoc]
        · have hrb16 : rb ≠ .X16 := (xreg_ne_scratch_of_not_mem hrb).1
          have hkb : get (wr s .X16 (key.eval (get s))) (.reg rb) = get s (.reg rb) :=
            congrArg UInt64.toBitVec (hx rb hrb16)
          refine ⟨.reg .X16, rfl, x16_mem_scratch, fun r hr => ?_, ?_⟩
          · simp only [ScrAddr.regs, List.mem_singleton] at hr; subst hr; exact hrb
          · change get (wr s .X16 (key.eval (get s))) (.reg .X16) =
              key.eval (get (wr s .X16 (key.eval (get s))))
            rw [get_wr_same]; dsimp only [key, ScrAddr.eval] at hkb ⊢; rw [hkb]

theorem scrOk_kill16_of_keeps {scr : List (Reg × BitVec 64)} {s s' : MachineData}
    (hscr : ScrOk armMach armScratch scr s)
    (hx : ∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) :
    ScrOk armMach armScratch (armKillScr [.reg .X16] scr) s' := by
  refine scrOk_kill_of_keeps hscr fun r hr hn16 => ?_
  cases r with
  | SP => exact absurd (show XRegOrSp.SP ∈ armScratch from hr) (by simp [armScratch])
  | reg x => exact congrArg UInt64.toBitVec (hx x fun e => hn16 (e ▸ by simp))

private theorem int64_ofNat_toBitVec (k : Nat) :
    (Int64.ofNat k).toBitVec = BitVec.ofNat 64 k := rfl

private theorem armPageAnchor_add {scale : Nat} {disp : Int64} {hi : BitVec 64} {lo : Int64}
    (h : armPageAnchor? scale disp = some (hi, lo)) :
    hi + lo.toBitVec = disp.toBitVec := by
  dsimp only [armPageAnchor?] at h
  split at h; · cases h
  split at h
  · rename_i hpos
    simp only [Bool.and_eq_true, Nat.blt_eq] at hpos
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [int64_ofNat_toBitVec]
      apply BitVec.eq_of_toNat_eq
      have hdiv : disp.toBitVec.toNat / 4096 * 4096 + disp.toBitVec.toNat % 4096 =
          disp.toBitVec.toNat := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have hlt64 : disp.toBitVec.toNat < 2 ^ 64 := disp.toBitVec.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hhi : disp.toBitVec.toNat / 4096 * 4096 < 2 ^ 64 := by omega
      have hlo : disp.toBitVec.toNat % 4096 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hlo, hdiv, Nat.mod_eq_of_lt hlt64]
    · cases h
  · split at h
    · rename_i hneg
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hneg
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hge : (-disp.toBitVec).toNat ≤ (((-disp.toBitVec).toNat + 4095) / 4096) * 4096 := by
          omega
        have hhi_sub :
            BitVec.ofNat 64 (((-disp.toBitVec).toNat + 4095) / 4096 * 4096 -
              (-disp.toBitVec).toNat) =
            BitVec.ofNat 64 (((-disp.toBitVec).toNat + 4095) / 4096 * 4096) -
              (-disp.toBitVec) := by
          apply BitVec.eq_of_toNat_eq
          have hlt1 : ((-disp.toBitVec).toNat + 4095) / 4096 * 4096 < 2 ^ 64 := by omega
          have hlt2 : (-disp.toBitVec).toNat < 2 ^ 64 := (-disp.toBitVec).isLt
          have hlt3 : ((-disp.toBitVec).toNat + 4095) / 4096 * 4096 -
              (-disp.toBitVec).toNat < 2 ^ 64 := by omega
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hlt3, Nat.mod_eq_of_lt hlt1]
          omega
        rw [int64_ofNat_toBitVec, hhi_sub]
        have hcancel :
            -(BitVec.ofNat 64 (((-disp.toBitVec).toNat + 4095) / 4096 * 4096)) +
              (BitVec.ofNat 64 (((-disp.toBitVec).toNat + 4095) / 4096 * 4096) -
                (-disp.toBitVec)) =
            -(-disp.toBitVec) := by bv_omega
        rw [hcancel, BitVec.neg_neg]
      · cases h
    · cases h

theorem armSetupAddrScr2_wp [Host] (scr : List (Reg × BitVec 64))
    (sa : Option (ScrAddr Reg)) (scale : Nat) (a : AddrArg Reg) (s : MachineData)
    (haregs : ∀ r ∈ a.regs, r ∉ armScratch) (hva : armAddrValid scale a = true)
    (hscr : ScrOk armMach armScratch scr s)
    (hsa : ScrAddrOk armMach armScratch (some (.reg .X16)) sa s) :
    let (setup, addr, scr', sa') := armSetupAddrScr2 scr sa scale a
    (∃ rx, addr.base = .low (.reg rx) .W64) ∧
    _root_.Program.wp (emitClean setup) (fun s' =>
      (∀ [Labels] p, addr.eval s' p = (a.eval (get s), s')) ∧
      (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg .X16] [] maskNone ∧
      ScrOk armMach armScratch scr' s' ∧
      ScrAddrOk armMach armScratch (some (.reg .X16)) sa' s') (fun _ _ => False) s := by
  cases a with
  | imm addr =>
    dsimp only [armSetupAddrScr2]
    refine ⟨⟨.X16, rfl⟩, armWp_mono (armMovImmScr_wp x16_mem_scratch addr hscr) ?_⟩
    rintro s' ⟨h16, hx, hsp, hdm, hst, hfr, hscr'⟩
    exact ⟨by intro _ p; rw [armAtReg_eval, h16, AddrArg.eval], hx, hsp, hdm, hst, hfr, hscr',
      trivial⟩
  | baseDisp base disp =>
    cases base with
    | reg rb =>
      have hrb16 : rb ≠ .X16 :=
        fun h => haregs (.reg rb) (by simp [AddrArg.regs]) (by simp [h, armScratch])
      dsimp only [armSetupAddrScr2]
      split
      · rename_i h0
        have hd : disp.toBitVec = 0#64 := by have := beq_iff_eq.mp h0; subst this; rfl
        refine ⟨⟨rb, rfl⟩, armWp_nil ⟨by
          intro _ p; rw [armAtReg_eval, AddrArg.eval, hd, BitVec.add_zero, get_reg],
          fun _ _ => rfl, rfl, rfl, rfl,
          Machine.Frame.refl (M := armMach) armCondReads s [.reg .X16] [] maskNone, hscr, hsa⟩⟩
      · split
        · refine ⟨⟨rb, rfl⟩, armWp_nil ⟨by
            intro _ p; rw [armAtDisp_eval, AddrArg.eval, get_reg],
            fun _ _ => rfl, rfl, rfl, rfl,
            Machine.Frame.refl (M := armMach) armCondReads s [.reg .X16] [] maskNone, hscr, hsa⟩⟩
        · cases hanc : armPageAnchor? scale disp with
          | none =>
            dsimp only
            refine ⟨⟨rb, rfl⟩, armWp_mono (armMovImmScr_wp x16_mem_scratch disp.toBitVec hscr) ?_⟩
            rintro s' ⟨h16, hx, hsp, hdm, hst, hfr, hscr'⟩
            exact ⟨by intro _ p; rw [armAtIdx_eval, AddrArg.eval, get_reg, hx rb hrb16, h16],
              hx, hsp, hdm, hst, hfr, hscr', trivial⟩
          | some p =>
            rcases p with ⟨hi, lo⟩
            dsimp only
            have hadd_eq := armPageAnchor_add hanc
            cases hadd : armAddSubImmI? false .W64 .X16 rb hi with
            | none =>
              dsimp only
              refine ⟨⟨rb, rfl⟩, armWp_mono (armMovImmScr_wp x16_mem_scratch disp.toBitVec hscr) ?_⟩
              rintro s' ⟨h16, hx, hsp, hdm, hst, hfr, hscr'⟩
              exact ⟨by intro _ p; rw [armAtIdx_eval, AddrArg.eval, get_reg, hx rb hrb16, h16],
                hx, hsp, hdm, hst, hfr, hscr', trivial⟩
            | some addIns =>
              dsimp only
              have hrbS : XRegOrSp.reg rb ∉ armScratch := haregs (.reg rb) (by simp [AddrArg.regs])
              by_cases hsaEq : (sa == some (ScrAddr.baseDisp (.reg rb) hi)) = true
              · simp only [hsaEq, ↓reduceIte]
                have hsa' := beq_iff_eq.mp hsaEq; subst hsa'
                rcases hsa with ⟨sr, hsr, hmem, hregs, heval⟩; cases hsr
                have h16 : (s.regs.getXReg .X16).toBitVec =
                    (s.regs.getXReg rb).toBitVec + hi := by
                  simpa [ScrAddr.eval, armMach, get_reg] using heval
                refine ⟨⟨.X16, rfl⟩, armWp_nil ⟨?_, fun _ _ => rfl, rfl, rfl, rfl,
                  Machine.Frame.refl (M := armMach) armCondReads s [.reg .X16] [] maskNone,
                  hscr, ⟨.reg .X16, rfl, hmem, hregs, heval⟩⟩⟩
                intro _ p
                rw [armAtDisp_eval, AddrArg.eval, get_reg, h16, BitVec.add_assoc, hadd_eq]
              · simp only [hsaEq, Bool.false_eq_true, ↓reduceIte]
                have hadd' : armAddSubImmI? false .W64 .X16 rb (Int64.ofBitVec hi).toBitVec =
                    some addIns := by simpa [Int64.toBitVec_ofBitVec] using hadd
                refine ⟨⟨.X16, rfl⟩,
                  armWp_mono (armSetupAddr_addImm12_wp rb (Int64.ofBitVec hi) hadd' s) ?_⟩
                rintro s' rfl
                rw [Int64.toBitVec_ofBitVec]
                refine ⟨?_, fun x hx => Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm,
                  rfl, rfl, rfl, frame_wr .X16 _ List.mem_cons_self maskNone,
                  scrOk_wr_kill hscr, ?_⟩
                · intro _ p
                  rw [armAtDisp_eval, AddrArg.eval, get_reg, Reg64s.getXReg_setXReg_same,
                    UInt64.toBitVec_ofBitVec, BitVec.add_assoc, hadd_eq]
                · refine ⟨.reg .X16, rfl, x16_mem_scratch,
                    fun r hr => by
                      simp only [ScrAddr.regs, List.mem_singleton] at hr; exact hr ▸ hrbS,
                    ?_⟩
                  simp only [ScrAddr.eval, get_reg, Reg64s.getXReg_setXReg_same,
                    Reg64s.getXReg_setXReg_of_ne _ _ _ _ hrb16.symm, UInt64.toBitVec_ofBitVec]
    | SP =>
      dsimp only [armSetupAddrScr2]
      refine ⟨⟨.X16, rfl⟩, ?_⟩
      split
      · rename_i h0
        have hd : disp.toBitVec = 0#64 := by have := beq_iff_eq.mp h0; subst this; rfl
        simp only [emitClean_cons, emitClean_nil]
        refine armWp_mono (armMovToX_wp .X16 .SP s) ?_
        rintro s' rfl
        refine ⟨by intro _ p; rw [armAtReg_eval, AddrArg.eval, hd, BitVec.add_zero, ← get_reg,
            get_wr_same],
          fun x hx => Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm, rfl, rfl, rfl,
          frame_wr .X16 (get s .SP) List.mem_cons_self maskNone, scrOk_wr_kill hscr, trivial⟩
      · split
        · simp only [emitClean_cons, emitClean_nil]
          refine armWp_mono (armDirFallsTo_wp (by
            intro _ p next jmp P hk
            simp only [t_step_simp, Reg64s.setRegOrSp, Reg64s.setRegOrSp64,
              Reg64s.getRegOrSp_sp64, ConstExpr.interp!, RegWidth.bits]
            rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
            exact hk _ rfl)) ?_
          rintro s' rfl
          refine ⟨by intro _ p; simp only [armAtReg_eval, AddrArg.eval, get_sp,
              Reg64s.getXReg_setXReg_same],
            fun x hx => Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm, rfl, rfl, rfl,
            frame_wr .X16 _ List.mem_cons_self maskNone, scrOk_wr_kill hscr, trivial⟩
        · rw [emitClean_append, emitClean_cons, emitClean_nil]
          refine armWp_append (armMovImm_wp .X16 disp.toBitVec s) ?_
          rintro s₁ rfl
          refine armWp_mono (armDirFallsTo_wp (by
            intro _ p next jmp P hk
            simp only [t_step_simp, ExtRegExpr.interp, BitVec.apply_extend,
              Reg64s.setRegOrSp, Reg64s.setRegOrSp64, Reg64s.getRegOrSp_sp64, RegWidth.bits,
              Reg64s.getRegOrZr64, RegOrZr.base, BitVec.unsigned]
            rw [Reg64s.getXReg_setXReg_same, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
            exact hk _ rfl)) ?_
          rintro s' rfl
          refine ⟨by intro _ p; simp only [armAtReg_eval, AddrArg.eval, get_sp,
              Reg64s.getXReg_setXReg_same]; rfl,
            fun x hx => by
              rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm,
                Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm],
            rfl, rfl, rfl, frame_wr .X16 _ List.mem_cons_self maskNone,
            scrOk_kill16_of_keeps hscr (fun x hx => by
              rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm,
                Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx.symm]), trivial⟩
  | baseIdxDisp base idx sc disp =>
    cases base with
    | SP => simp [armAddrValid] at hva
    | reg rb =>
      cases idx with
      | SP => simp [armAddrValid] at hva
      | reg ri =>
        have hrb := haregs (.reg rb) (by simp [AddrArg.regs])
        have hri := haregs (.reg ri) (by simp [AddrArg.regs])
        have hri16 : ri ≠ .X16 := (xreg_ne_scratch_of_not_mem hri).1
        obtain ⟨hnoSp, hwp⟩ := armSetupIdxDispAddrScr_wp scr sa false scale rb ri sc disp s hri16
          hva hscr hsa
        refine ⟨hnoSp, armWp_mono hwp ?_⟩
        rintro s' ⟨hev, hx, hsp, hdm, hst, hfr, hscr', hsa'⟩
        refine ⟨fun {_} p => ?_, hx, hsp, hdm, hst, hfr, hscr', hsa' hrb hri⟩
        dsimp only [armSetupIdxDispAddrScr] at hev ⊢
        rw [hev p]; simp [AddrArg.eval, get_reg]

theorem armSetupIdxDisp_wp [Host] (zextIdx : Bool) (scale : Nat) (rb ri : XReg)
    (sc : AddrScale) (disp : Int64) (s : MachineData) (hri16 : ri ≠ .X16)
    (hva : armAddrIdxValid scale sc disp = true) :
    let (setup, addr) := armSetupIdxDispIns zextIdx scale rb ri sc disp
    (∃ rx, addr.base = .low (.reg rx) .W64) ∧
    _root_.Program.wp (emitClean setup) (fun s' =>
      (∀ [Labels] p, addr.eval s' p =
        ((s.regs.getXReg rb).toBitVec +
          ((if zextIdx then ((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64
            else (s.regs.getXReg ri).toBitVec) <<< sc.shift) + disp.toBitVec, s')) ∧
      (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg .X16] [] maskNone) (fun _ _ => False) s := by
  have ⟨h1, h2⟩ :=
    armSetupIdxDispAddrScr_wp [] none zextIdx scale rb ri sc disp s hri16 hva (scrOk_nil s) trivial
  exact ⟨h1, armWp_mono h2 fun _ ⟨h1, h2, h3, h4, h5, h6, _⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

theorem armSetupAddrZext_wp [Host] (scale : Nat) (base idx : Reg) (sc : AddrScale)
    (disp : Int64) (s : MachineData) (hidx : idx ∉ armScratch)
    {setup : List Instr} {addr : AddrExpr}
    (hsa : armSetupAddrZextIns scale base idx sc disp = some (setup, addr)) :
    ∃ (rb ri : XReg), base = .reg rb ∧ idx = .reg ri ∧
      (∃ rx, addr.base = .low (.reg rx) .W64) ∧
      _root_.Program.wp (emitClean setup) (fun s' =>
        (∀ [Labels] p, addr.eval s' p =
          ((s.regs.getXReg rb).toBitVec +
            (((s.regs.getXReg ri).toBitVec.setWidth 32).setWidth 64 <<< sc.shift) +
            disp.toBitVec, s')) ∧
        (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
        s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
        armMach.Frame armCondReads s s' [.reg .X16] [] maskNone) (fun _ _ => False) s := by
  cases base with
  | SP => simp [armSetupAddrZextIns, armSetupAddrZextScr2] at hsa
  | reg rb =>
    cases idx with
    | SP => simp [armSetupAddrZextIns, armSetupAddrZextScr2] at hsa
    | reg ri =>
      dsimp only [armSetupAddrZextIns, armSetupAddrZextScr2] at hsa
      split at hsa
      · rename_i hva
        simp only [Option.map_some, Option.some.injEq] at hsa
        have hri16 : ri ≠ .X16 := (xreg_ne_scratch_of_not_mem hidx).1
        have h := armSetupIdxDisp_wp true scale rb ri sc disp s hri16 hva
        dsimp only [armSetupIdxDispIns] at h
        have ⟨hs1, hs2⟩ := Prod.mk.inj hsa
        rw [hs1, hs2] at h
        exact ⟨rb, ri, rfl, rfl, h.1, h.2⟩
      · simp at hsa

theorem armSetupAddr_wp [Host] (scale : Nat) (a : AddrArg Reg) (s : MachineData)
    (haregs : ∀ r ∈ a.regs, r ∉ armScratch) (hva : armAddrValid scale a = true) :
    let (setup, addr) := armSetupAddrIns scale a
    (∃ rx, addr.base = .low (.reg rx) .W64) ∧
    _root_.Program.wp (emitClean setup) (fun s' =>
      (∀ [Labels] p, addr.eval s' p = (a.eval (get s), s')) ∧
      (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg .X16] [] maskNone) (fun _ _ => False) s := by
  have ⟨h1, h2⟩ := armSetupAddrScr2_wp [] none scale a s haregs hva (scrOk_nil s) trivial
  exact ⟨h1, armWp_mono h2 fun _ ⟨h1, h2, h3, h4, h5, h6, _⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩


end LeanQbe.T.Arm64
