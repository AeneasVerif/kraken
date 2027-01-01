module

public import LeanQbe.T.Arm64.IselNarrow
public import LeanQbe.T.Arm64.IselShiftLemmas
public import LeanQbe.T.Arm64.IselLemmas30
import Kraken.AArch64.Parser

/-!
# Arm64 Rank-9 Narrow Compare & Fused Load-Compare Proofs (`IselNarrowLemmas`)

Verifies `armMach.FallsTo` simulation, `FlagCmpOk`, label-freedom, and `ParserChecks` for:
* `armCmpZextOp`: zero-provenance `8`/`16`-bit compare eliding `UBFM #0, #7`/`#15`.
* `armCmpZeroZextJcc`: 1-instruction `CBZ`/`CBNZ w_x, l` under `AbiGprHolds`.
* `armCmpMem` & `armCmpMemFlagsOut`: `GprTarget.cmpMem_spec` and `cmpMem_flags_spec`
  (`LDRSB`/`LDRSH`/`LDRB`/`LDRH`/`LDR` + `CMP`, plus the reversed `pb - mem` swapped-condition
  form `armCmpMemSwapSeq`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

/-! ## 1. Shared `armCmpSeqFinish` & Arithmetic Helpers -/

private theorem setWidth32_eq_iff {n : Nat} (hn : n ≤ 32) (a b : BitVec n) :
    (a.setWidth 32 == b.setWidth 32) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; constructor
  · intro h; have h' := congrArg (BitVec.setWidth n) h
    rwa [BitVec.setWidth_setWidth_of_le _ hn, BitVec.setWidth_setWidth_of_le _ hn,
      BitVec.setWidth_eq, BitVec.setWidth_eq] at h'
  · rintro rfl; rfl
private theorem armCmpSeqFinish_wp [Host] {cmpCode : List Instr} {cond : ArmCond}
    {dst : PDst Reg Empty ArmCond .bool} {c : List Instr} {clob : FlagMask}
    {res : Bool} {s : MachineData} {fk : MachineData → Prop}
    (hcmp : _root_.Program.wp (emitClean cmpCode) (fun sx =>
      cond.interp sx.status = res ∧ fk sx ∧ sx.dmem = s.dmem ∧
      armMach.Frame armCondReads s sx armScratch [] maskNZCV) (fun _ _ => False) s)
    (hfk : ∀ sx sy : MachineData, fk sx → sy.status = sx.status →
      ((∀ r ∈ dst.gprs, r ∉ armScratch) → sy.regs.getXReg .X16 = sx.regs.getXReg .X16) → fk sy)
    (hfin : armCmpSeqFinish cmpCode cond dst = some (c, clob)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      armMach.PDstHolds s' .bool dst res ∧
      (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
      fk s' ∧ armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (dst.gprs ++ armScratch) [] clob)
      (fun _ _ => False) s := by
  cases dst with
  | vec v => exact v.elim
  | flag cf =>
    delta armCmpSeqFinish at hfin; dsimp only at hfin; by_cases heq : (cf == cond) = true
    · rw [ite_eq_left heq] at hfin; simp only [beq_iff_eq] at heq; subst heq
      rcases Option.some.inj hfin with ⟨rfl, rfl⟩
      refine armWp_mono hcmp ?_; rintro sx ⟨hcc, hfx, hdm, hfr⟩
      exact ⟨by simpa [Machine.PDstHolds, Machine.evalCond] using hcc,
        (fun _ h => nomatch h), hfx, hdm, hfr⟩
    · rw [ite_eq_right heq] at hfin; cases hfin
  | gpr r => cases r with
    | SP => cases hfin
    | reg d =>
      rcases Option.some.inj hfin with ⟨rfl, rfl⟩
      rw [emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append hcmp ?_; rintro sx ⟨hcc, hfx, hdm, hfr⟩
      refine armWp_mono (armCset64_wp d cond sx) ?_; rintro sy rfl
      have habi : AbiGprHolds (armMach.getGpr (wr sx d
          (BitVec.ofNat 64 (cond.interp sx.status).toNat)) (.reg d)) .bool res := by
        simp only [AbiGprHolds, get_wr_same, hcc]
      refine ⟨habi.toGprHolds, (fun _ h => by cases h; exact habi),
        hfk sx (wr sx d _) hfx rfl (fun hd => Reg64s.getXReg_setXReg_of_ne sx.regs d .X16 _
          fun e => hd (.reg .X16) (by simp [e]) x16_mem_scratch), hdm, armFrame_nzcv fun r hr => ?_⟩
      have hne : r ≠ .reg d ∧ r ∉ armScratch :=
        ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
      rw [get_wr_of_ne sx d _ r hne.1]; exact hfr.1 r hne.2
private theorem of_ite_not_none {α : Type} {b : Bool} {x : Option α} {v : α}
    (h : (if !b then none else x) = some v) : b = true ∧ x = some v := by
  cases b with | false => cases h | true => exact ⟨rfl, h⟩
private theorem armSubsReg_wp [Host] (w : RegWidth) {ra rb : XReg} {x y : BitVec w.bits}
    {s s₃ : MachineData}
    (hx : (s₃.regs.getXReg ra).toBitVec.setWidth w.bits = x)
    (hy : (s₃.regs.getXReg rb).toBitVec.setWidth w.bits = y)
    (hd₃ : s₃.dmem = s.dmem) (hfr₃ : armMach.Frame armCondReads s s₃ armScratch [] maskNone) :
    _root_.Program.wp (emitClean [armIselInsI (.SUBS_s (xzr w) (zr ra w) (sh rb))])
      (fun sx => sx.regs = s₃.regs ∧ sx.status = StatusFlags.subs (x - y) x y ∧
        sx.dmem = s.dmem ∧
        armMach.Frame armCondReads s sx armScratch [] maskNZCV) (fun _ _ => False) s₃ := by
  rw [emitClean_cons, emitClean_nil]; cases w
  all_goals
    refine armWp_mono (armStatusScratch_after (armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_zero, Int.toNat_zero,
        BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits, hx, hy]
      exact hk _ rfl) hd₃ hfr₃) ?_
    rintro sx ⟨hrg, hst, hdm, hfr⟩; exact ⟨hrg, hst, hdm, hfr⟩
private theorem seNat_of_int {m a b : Nat} (hm : m ≤ 32) :
    ((b : Int) - (2 ^ 32 : Nat) = (a : Int) - (2 ^ m : Nat)) → b = 2 ^ 32 - 2 ^ m + a := by
  intro h; have hpow : 2 ^ m ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hm
  have h1 : (b : Int) + (2 ^ m : Nat) = (a : Int) + (2 ^ 32 : Nat) := by
    have h' := congrArg (fun x : Int => x + (2 ^ 32 : Nat) + (2 ^ m : Nat)) h
    rw [Int.sub_add_cancel] at h'
    rw [Int.sub_eq_add_neg, Int.add_right_comm, ← Int.sub_eq_add_neg, Int.sub_add_cancel] at h'
    exact h'
  have h2 : b + 2 ^ m = a + 2 ^ 32 := Int.ofNat.inj (by simpa [Int.natCast_add] using h1)
  apply Nat.add_right_cancel (m := 2 ^ m)
  rw [Nat.add_right_comm, Nat.sub_add_cancel hpow, Nat.add_comm (2 ^ 32), h2]

private theorem cmp_subword_signed_32 {m : Nat} (hm : m = 8 ∨ m = 16) (o : CmpOp)
    (x y : BitVec m) :
    o.evalBits (x.signExtend 32) (y.signExtend 32) = o.evalBits x y := by
  by_cases hs : armIsSignedCmp o = true
  · exact cmp_subword_signed hm o hs x y
  · have hle : m ≤ 32 := by rcases hm with rfl | rfl <;> decide
    have hpow : 2 ^ m ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hle
    have hmsb : ∀ z : BitVec m, (z.signExtend 32).msb = z.msb := fun z => by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
      have hz : z.msb = z.getLsbD (m - 1) := by
        rcases hm with rfl | rfl <;> exact BitVec.msb_eq_getLsbD_last z
      rw [hz]; rcases hm with rfl | rfl <;>
        simp only [Nat.reduceSub, Nat.reduceLT, decide_true, Bool.true_and, ↓reduceIte]
    have hseNat : ∀ z : BitVec m,
        (z.signExtend 32).toNat =
          if z.msb then 2 ^ 32 - 2 ^ m + z.toNat else z.toNat := fun z => by
      have hti := BitVec.toInt_signExtend_of_le (x := z) hle
      rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, hmsb z] at hti
      cases hz : z.msb
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hti ⊢
        exact Int.ofNat.inj hti
      · simp only [hz, ↓reduceIte] at hti ⊢
        exact seNat_of_int hle hti
    have hmle : ∀ z : BitVec m, z.msb = true ↔ 2 ^ (m - 1) ≤ z.toNat := fun z => by
      rw [BitVec.msb_eq_decide, decide_eq_true_eq]
    have hult : ∀ a b : BitVec m,
        (a.signExtend 32).ult (b.signExtend 32) = a.ult b := fun a b => by
      simp only [BitVec.ult, hseNat]
      cases ha' : a.msb <;> cases hb' : b.msb
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · have ha2 : a.toNat < 2 ^ (m - 1) := Nat.lt_of_not_ge fun h => by
          have := (hmle a).mpr h; rw [ha'] at this; cases this
        have hb2 : 2 ^ (m - 1) ≤ b.toNat := (hmle b).mp hb'
        have hab : a.toNat < b.toNat := Nat.lt_of_lt_of_le ha2 hb2
        have hlt2 : a.toNat < 2 ^ 32 - 2 ^ m + b.toNat :=
          Nat.lt_of_lt_of_le hab (Nat.le_add_left _ _)
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true hab, decide_eq_true hlt2]
      · have ha2 : 2 ^ (m - 1) ≤ a.toNat := (hmle a).mp ha'
        have hb2 : b.toNat < 2 ^ (m - 1) := Nat.lt_of_not_ge fun h => by
          have := (hmle b).mpr h; rw [hb'] at this; cases this
        have hba : ¬ a.toNat < b.toNat :=
          Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_of_lt_of_le hb2 ha2))
        have hge : ¬ 2 ^ 32 - 2 ^ m + a.toNat < b.toNat :=
          Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le hb2 ha2))
            (Nat.le_add_left _ _))
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false hba, decide_eq_false hge]
      · simp only [↓reduceIte, Nat.add_lt_add_iff_left]
    have heq : (x.signExtend 32 = y.signExtend 32) ↔ x = y := by
      refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
      have h' := congrArg (BitVec.setWidth m) h
      simpa only [setWidth_signExtend_self hle] using h'
    have hule_eq : ∀ {w : Nat} (u v : BitVec w), u.ule v = !(v.ult u) := fun u v => by
      rw [Bool.eq_iff_iff]
      simp only [BitVec.ule, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, Nat.not_lt]
    have hule : ∀ a b : BitVec m,
        (a.signExtend 32).ule (b.signExtend 32) = a.ule b := fun a b => by
      rw [hule_eq, hule_eq, hult]
    cases o with
    | eq =>
      dsimp only [CmpOp.evalBits]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact heq
    | ne =>
      dsimp only [CmpOp.evalBits]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact not_congr heq
    | ult => exact hult x y
    | ule => exact hule x y
    | ugt => dsimp only [CmpOp.evalBits]; exact hult y x
    | uge => dsimp only [CmpOp.evalBits]; exact hule y x
    | slt | sle | sgt | sge => exact absurd (by rfl : armIsSignedCmp _ = true) hs

/-! ## 2. Zero-Provenance Narrow Compare (`armCmpZextOp`, `armCmpZeroZextJcc`) -/

/-- Label-freedom for `armCmpZextOp`. -/
theorem armCmpZextOp_noLab {o : CmpOp} {n : Nat} {az bz : Bool}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool}
    {c : List Directive} {clob : FlagMask}
    (hc : armCmpZextOp o n az bz pa pb dst = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab hc l

private theorem armAbi32 {n : Nat} (_hn : n ≤ 32) {s : MachineData} {rx : XReg} {v : BitVec n}
    (h : AbiGprHolds (armMach.getGpr s (.reg rx)) (.bits n) v) :
    (s.regs.getXReg rx).toBitVec.setWidth 32 = v.setWidth 32 := by
  have h1 := h.2
  simp only [get_reg] at h1
  rw [h1, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

private theorem armCmpZext_movSubs_wp [Host] {r : XReg} {scr : XReg}
    (hscr : (.reg scr : Reg) ∈ armScratch) (hne : r ≠ scr) {vr vs : BitVec 32} {s : MachineData}
    {swap : Bool} (hr : (s.regs.getXReg r).toBitVec.setWidth 32 = vr) :
    _root_.Program.wp (emitClean (armMovImmI scr (vs.setWidth 64) ++
        [armIselInsI (if swap then .SUBS_s (xzr .W32) (zr scr .W32) (sh r)
          else .SUBS_s (xzr .W32) (zr r .W32) (sh scr))]))
      (fun sx => sx.status = (if swap then StatusFlags.subs (vs - vr) vs vr
          else StatusFlags.subs (vr - vs) vr vs) ∧
        sx.dmem = s.dmem ∧ armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  rw [emitClean_append]
  refine armWp_append (armMovImm_wp scr (vs.setWidth 64) s) ?_
  rintro s₁ rfl
  have hfr₁ := frame_wr (s := s) scr (vs.setWidth 64) hscr maskNone
  have hsc : ((wr s scr (vs.setWidth 64)).regs.getXReg scr).toBitVec.setWidth (RegWidth.W32).bits =
      vs := by
    rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  have hr1 : ((wr s scr (vs.setWidth 64)).regs.getXReg r).toBitVec.setWidth (RegWidth.W32).bits =
      vr := by
    rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hne.symm]; exact hr
  cases swap
  · exact armWp_mono (armSubsReg_wp (s := s) .W32 hr1 hsc rfl hfr₁)
      fun _ ⟨_, hst, hdm, hfr⟩ => ⟨hst, hdm, hfr⟩
  · exact armWp_mono (armSubsReg_wp (s := s) .W32 hsc hr1 rfl hfr₁)
      fun _ ⟨_, hst, hdm, hfr⟩ => ⟨hst, hdm, hfr⟩

/-- `FallsTo` specification for `armCmpZextOp` under `AbiGprHolds` provenance (`az`/`bz`). -/
theorem armCmpZextOp_spec {h : Host} {k : Nat} {o : CmpOp} {n : Nat} {az bz : Bool}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool}
    {c : List Directive} {clob : FlagMask} {va vb : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armCmpZextOp o n az bz pa pb dst = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ armScratch)
    (hd : ∀ r ∈ dst.gprs, r ∉ armScratch)
    (hpa : if az then ∃ rx, pa = .gpr rx ∧ AbiGprHolds (armMach.getGpr s rx) (.bits n) va
           else armMach.PArgHolds s (.bits n) pa va)
    (hpb : if bz then ∃ ry, pb = .gpr ry ∧ AbiGprHolds (armMach.getGpr s ry) (.bits n) vb
           else armMach.PArgHolds s (.bits n) pb vb) :
    armMach.FallsTo armCondReads h k c (dst.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool dst (o.evalBits va vb) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  have hga : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_left _ hr)
  have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_right _ hr)
  have hpa0 : armMach.PArgHolds s (.bits n) pa va := by
    cases az; exact hpa; rcases hpa with ⟨_, rfl, ha⟩; exact ha.toGprHolds
  have hpb0 : armMach.PArgHolds s (.bits n) pb vb := by
    cases bz; exact hpb; rcases hpb with ⟨_, rfl, hb⟩; exact hb.toGprHolds
  have fallback : armCmpOpIns o n pa pb dst = some (ci, clob) →
      armMach.FallsTo armCondReads h k (emitClean ci) (dst.gprs ++ armScratch) [] clob s
        (fun s' => armMach.PDstHolds s' .bool dst (o.evalBits va vb) ∧
          armMach.mem s' = armMach.mem s) post := fun hf => by
    have hd' : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch := by
      simpa [tupDstGprs] using hd
    refine armFallsTo_of_wp (armWp_mono (armCmpOp_wp o pa pb dst hf hga hgb hd' hpa0 hpb0) ?_)
    rintro s' ⟨hpd, _, hdm, hfr⟩
    rw [show tupDstGprs (ts := [.bool]) (dst, ()) = dst.gprs by
      delta tupDstGprs; exact List.append_nil _] at hfr
    exact ⟨⟨hpd, hdm⟩, hfr⟩
  have finish : ∀ {cmpCode cond}, armCmpSeqFinish cmpCode cond dst = some (ci, clob) →
      _root_.Program.wp (emitClean cmpCode) (fun sx =>
        cond.interp sx.status = o.evalBits va vb ∧ sx.dmem = s.dmem ∧
        armMach.Frame armCondReads s sx armScratch [] maskNZCV) (fun _ _ => False) s →
      armMach.FallsTo armCondReads h k (emitClean ci) (dst.gprs ++ armScratch) [] clob s
        (fun s' => armMach.PDstHolds s' .bool dst (o.evalBits va vb) ∧
          armMach.mem s' = armMach.mem s) post := fun hfin hwp =>
    armFallsTo_of_wp (armWp_mono (armCmpSeqFinish_wp (res := o.evalBits va vb)
      (fk := fun _ => True)
      (armWp_mono hwp fun _ ⟨h1, h2, h3⟩ => ⟨h1, trivial, h2, h3⟩)
      (fun _ _ h _ _ => h) hfin) fun _ ⟨hpd, _, _, hdm, hfr⟩ => ⟨⟨hpd, hdm⟩, hfr⟩)
  delta armCmpZextOpIns at hc
  by_cases hcond : ((n == 8 || n == 16) && !armIsSignedCmp o) = true
  · rw [ite_eq_left hcond] at hc
    have h816 : n = 8 ∨ n = 16 := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond; exact hcond.1
    have hsgn : armIsSignedCmp o = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; exact hcond.2
    have hn32 : n ≤ 32 := by rcases h816 with rfl | rfl <;> decide
    have hev : o.evalBits (va.setWidth 32) (vb.setWidth 32) = o.evalBits va vb :=
      cmp_subword_unsigned h816 o hsgn va vb
    cases pa with
    | vec v => exact v.elim
    | imm ca => cases pb with
      | vec v => exact v.elim
      | imm _ => exact fallback hc
      | gpr r2 => cases r2 with
        | SP => exact fallback hc
        | reg rb =>
          cases bz
          · exact fallback hc
          · simp only [↓reduceIte] at hc hpb
            rcases hpb with ⟨ry, hry, hbi⟩
            have hry' : ry = .reg rb := (PArg.gpr.inj hry).symm; subst hry'
            have hrb32 := armAbi32 hn32 hbi
            rw [show ca = va from hpa0] at hc
            cases hci : armCmpImmIns? .W32 rb (va.setWidth 32) with
            | some cmp =>
              simp only [hci] at hc
              have heval : o.swap.evalBits (vb.setWidth 32) (va.setWidth 32) =
                  o.evalBits va vb := by
                rw [cmp_subword_unsigned h816 o.swap
                  (by cases o <;> first | exact absurd hsgn (by decide) | rfl)
                  vb va, CmpOp.swap_evalBits]
              exact finish hc (armWp_mono
                (armCmpImm_wp (Or.inl rfl) .W32 rfl rb (va.setWidth 32) hci s)
                fun _ ⟨hst, hdm, hfr⟩ =>
                  ⟨by rw [hrb32] at hst; rw [hst, armCmpCond_subs (Or.inl rfl), heval], hdm, hfr⟩)
            | none =>
              simp only [hci] at hc
              have hne : rb ≠ .X16 :=
                fun e => hgb (.reg rb) List.mem_cons_self (e ▸ x16_mem_scratch)
              exact finish hc (armWp_mono
                (armCmpZext_movSubs_wp (swap := true) x16_mem_scratch hne hrb32)
                fun _ ⟨hst, hdm, hfr⟩ =>
                  ⟨by simp only [↓reduceIte] at hst; rw [hst, armCmpCond_subs (Or.inl rfl), hev],
                    hdm, hfr⟩)
    | gpr r1 => cases r1 with
      | SP => exact fallback hc
      | reg ra => cases pb with
        | vec v => exact v.elim
        | imm cb =>
          cases az
          · exact fallback hc
          · simp only [↓reduceIte] at hc hpa
            rcases hpa with ⟨rx, hrx, hai⟩
            have hrx' : rx = .reg ra := (PArg.gpr.inj hrx).symm; subst hrx'
            have hra32 := armAbi32 hn32 hai
            rw [show cb = vb from hpb0] at hc
            refine finish hc ?_
            dsimp only [armCmpZextRegImm32]
            cases hci : armCmpImmIns? .W32 ra (vb.setWidth 32) with
            | some cmp =>
              exact armWp_mono (armCmpImm_wp (Or.inl rfl) .W32 rfl ra (vb.setWidth 32) hci s)
                fun _ ⟨hst, hdm, hfr⟩ =>
                  ⟨by rw [hra32] at hst; rw [hst, armCmpCond_subs (Or.inl rfl), hev], hdm, hfr⟩
            | none =>
              have hne : ra ≠ .X17 :=
                fun e => hga (.reg ra) List.mem_cons_self (e ▸ x17_mem_scratch)
              exact armWp_mono (armCmpZext_movSubs_wp (swap := false) x17_mem_scratch hne hra32)
                fun _ ⟨hst, hdm, hfr⟩ =>
                  ⟨by simp only [Bool.false_eq_true, ↓reduceIte] at hst
                      rw [hst, armCmpCond_subs (Or.inl rfl), hev], hdm, hfr⟩
        | gpr r2 => cases r2 with
          | SP => exact fallback hc
          | reg rb =>
            by_cases hboth : (az && bz) = true
            · obtain ⟨rfl, rfl⟩ := (Bool.and_eq_true _ _).mp hboth
              simp only [Bool.and_self, ↓reduceIte] at hc hpa hpb
              rcases hpa with ⟨_, hrx, hai⟩; rcases hpb with ⟨_, hry, hbi⟩
              cases PArg.gpr.inj hrx; cases PArg.gpr.inj hry
              exact finish hc (armWp_mono (armSubsReg_wp .W32 (armAbi32 hn32 hai)
                (armAbi32 hn32 hbi) rfl
                (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone))
                fun _ ⟨_, hst, hdm, hfr⟩ =>
                  ⟨by rw [hst, armCmpCond_subs (Or.inl rfl), hev], hdm, hfr⟩)
            · dsimp only at hc; rw [ite_eq_right hboth] at hc; exact fallback hc
  · rw [ite_eq_right hcond] at hc; exact fallback hc

/-- Label-freedom for `armCmpZeroZextJcc`. -/
theorem armCmpZeroZextJcc_noLab {isZext : Bool} {co : CmpOp} {n : Nat} {r : Reg} {l : Sym}
    {c : List Directive} {clob : FlagMask}
    (hc : armCmpZeroZextJcc isZext co n r l = some (c, clob)) (lab : Sym) :
    Kraken.Directive.label lab ∉ c :=
  emitCleanPair_noLab hc lab

/-! ## 2b. Compare-Against-Zero Branches (`CBZ`/`CBNZ`/`TBZ`/`TBNZ`) -/

private theorem bv_slt_zero_eq_getLsbD {n : Nat} (_hn : 0 < n) (v : BitVec n) :
    v.slt 0#n = v.getLsbD (n - 1) := by
  have h1 : v.slt 0#n = v.msb := by
    simp only [BitVec.slt, BitVec.toInt_eq_msb_cond,
      BitVec.msb_zero, BitVec.toNat_zero, Bool.false_eq_true, ↓reduceIte]
    cases hv : v.msb
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      exact Int.not_lt.mpr (Int.natCast_nonneg v.toNat)
    · simp only [↓reduceIte, decide_eq_true_eq]
      have hlt := Int.add_lt_add_right (Int.ofNat_lt.mpr v.isLt) (-((2 ^ n : Nat) : Int))
      rwa [Int.add_right_neg, ← Int.sub_eq_add_neg] at hlt
  rw [h1, BitVec.msb_eq_getLsbD_last]

private theorem cmp_ule_zero {n : Nat} (v : BitVec n) :
    CmpOp.ule.evalBits v 0#n = (v == 0#n) := by
  dsimp only [CmpOp.evalBits]; rw [BitVec.ule, Bool.eq_iff_iff]
  simp only [BitVec.toNat_zero, Nat.le_zero, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun h => BitVec.eq_of_toNat_eq (h.trans BitVec.toNat_zero.symm),
    fun h => h ▸ BitVec.toNat_zero⟩

private theorem cmp_ugt_zero {n : Nat} (v : BitVec n) :
    CmpOp.ugt.evalBits v 0#n = (v != 0#n) := by
  dsimp only [CmpOp.evalBits]; rw [BitVec.ult, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, bne_iff_ne]
  exact ⟨fun h he => by subst he; exact Nat.not_lt_zero _ h,
    fun h => by
      rw [BitVec.toNat_zero]
      exact Nat.pos_of_ne_zero fun hz =>
        h (BitVec.eq_of_toNat_eq (by rw [hz, BitVec.toNat_zero]))⟩

theorem eval_cbz_cbnz {h : Host} {k j : Nat} (w : RegWidth) (isNz : Bool)
    (x : XReg) (l : Sym) {s : MachineData} {post : MachineState → Prop}
    (hc : [ins (w := w) (if isNz then .CBNZ (zr x w) (.label l)
        else .CBZ (zr x w) (.label l))].IsInfixAt (armMach.prog h) k)
    (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (hk : ((if isNz then (s.regs.getXReg x).toBitVec.setWidth w.bits != 0#w.bits
        else (s.regs.getXReg x).toBitVec.setWidth w.bits == 0#w.bits) = true →
        armMach.Run h j s post) ∧
      ((if isNz then (s.regs.getXReg x).toBitVec.setWidth w.bits != 0#w.bits
        else (s.regs.getXReg x).toBitVec.setWidth w.bits == 0#w.bits) = false →
        armMach.Run h (k + 1) s post)) :
    armMach.Run h k s post := by
  letI := h
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  have hl' : Kraken.Labels.label! l = Host.addrOf j := hl
  have h1 := hk.1; have h2 := hk.2
  cases w <;> cases isNz <;> simp only [t_step_simp, RegWidth.bits, MemWidth.bits,
      BitVec.setWidth_eq, Bool.false_eq_true, ↓reduceIte, hl'] at h1 h2 ⊢
  all_goals
    split <;> rename_i hc' <;> dsimp only [Kraken.Effects.All]
    · first
        | exact h1 hc' | exact h2 hc' | exact h1 (beq_iff_eq.mpr hc')
        | exact h2 (bne_eq_false_iff_eq.mpr hc')
        | exact h1 (bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hc'))
        | exact h2 (bne_eq_false_iff_eq.mpr (beq_iff_eq.mp hc'))
    · first
        | exact h2 (Bool.eq_false_iff.mpr hc') | exact h1 (Bool.eq_false_iff.mpr hc')
        | exact h2 (beq_false_of_ne hc') | exact h1 (bne_iff_ne.mpr hc')
        | exact h2 (beq_false_of_ne (mt beq_iff_eq.mpr hc'))
        | exact h1 (bne_iff_ne.mpr (mt beq_iff_eq.mpr hc'))

theorem eval_tbz_tbnz {h : Host} {k j : Nat} (w : RegWidth) (isNz : Bool)
    (x : XReg) (bit : Nat) (l : Sym) {s : MachineData} {post : MachineState → Prop}
    (hblt : bit < w.bits)
    (hc : [ins (w := w) (if isNz then .TBNZ (zr x w) bit (.label l)
        else .TBZ (zr x w) bit (.label l))].IsInfixAt (armMach.prog h) k)
    (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (hk : ((if isNz then ((s.regs.getXReg x).toBitVec.setWidth w.bits).getLsbD bit
        else !((s.regs.getXReg x).toBitVec.setWidth w.bits).getLsbD bit) = true →
        armMach.Run h j s post) ∧
      ((if isNz then ((s.regs.getXReg x).toBitVec.setWidth w.bits).getLsbD bit
        else !((s.regs.getXReg x).toBitVec.setWidth w.bits).getLsbD bit) = false →
        armMach.Run h (k + 1) s post)) :
    armMach.Run h k s post := by
  letI := h
  refine Host.eventually_of_interp_cps (List.isInfixAt_singleton.mp hc) ?_
  have hl' : Kraken.Labels.label! l = Host.addrOf j := hl
  have h1 := hk.1; have h2 := hk.2
  cases w <;> cases isNz <;> simp only [t_step_simp, RegWidth.bits, MemWidth.bits,
      Bool.false_eq_true, ↓reduceIte, hl'] at h1 h2 ⊢
  · cases hbit : ((s.regs.getXReg x).toBitVec.setWidth 32).getLsbD bit <;>
      simp only [hbit, Bool.not_false, Bool.not_true] at h1 h2 ⊢
    · exact h1 trivial
    · exact h2 trivial
  · cases hbit : ((s.regs.getXReg x).toBitVec.setWidth 32).getLsbD bit <;>
      simp only [hbit] at h1 h2 ⊢
    · exact h2 trivial
    · exact h1 trivial
  · have hsw : ((s.regs.getXReg x).toBitVec.setWidth 64).getLsbD bit =
        (s.regs.getXReg x).toBitVec.getLsbD bit := by
      rw [BitVec.getLsbD_setWidth, decide_eq_true hblt, Bool.true_and]
    rw [hsw] at h1 h2 ⊢
    cases hbit : (s.regs.getXReg x).toBitVec.getLsbD bit <;>
      simp only [hbit, Bool.not_false, Bool.not_true] at h1 h2 ⊢
    · exact h1 trivial
    · exact h2 trivial
  · have hsw : ((s.regs.getXReg x).toBitVec.setWidth 64).getLsbD bit =
        (s.regs.getXReg x).toBitVec.getLsbD bit := by
      rw [BitVec.getLsbD_setWidth, decide_eq_true hblt, Bool.true_and]
    rw [hsw] at h1 h2 ⊢
    cases hbit : (s.regs.getXReg x).toBitVec.getLsbD bit <;>
      simp only [hbit] at h1 h2 ⊢
    · exact h2 trivial
    · exact h1 trivial

private theorem armCmpZero_run_cb {h : Host} {k j : Nat} {co : CmpOp} {n : Nat} {x : XReg}
    {l : Sym} {v : BitVec n} {s : MachineData} {post : MachineState → Prop} (isNz : Bool)
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (hvx : (s.regs.getXReg x).toBitVec.setWidth n = v)
    (hc : (emitClean (armCmpZeroCbIns isNz n x l) : List Directive).IsInfixAt (armMach.prog h) k)
    (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] maskNone → s'.dmem = s.dmem →
      (co.evalBits v 0#n = true → armMach.Run h j s' post) ∧
      (co.evalBits v 0#n = false →
        armMach.Run h (k + (emitClean (armCmpZeroCbIns isNz n x l) : List Directive).length)
          s' post))
    (hco : co.evalBits v 0#n = if isNz then (v != 0#n) else (v == 0#n)) :
    armMach.Run h k s post := by
  letI := h
  have hrun :=
    hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
  have run816 : (n = 8 ∨ n = 16) → armMach.Run h k s post := fun h816 => by
    have hcond : (n == 32 || n == 64) = false := by rcases h816 with rfl | rfl <;> rfl
    have hn0 : 0 < n := by rcases h816 with rfl | rfl <;> decide
    have hn32 : n ≤ 32 := by rcases h816 with rfl | rfl <;> decide
    dsimp only [armCmpZeroCbIns] at hc hk
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil] at hc
    have hpair := List.IsInfixAt.append (a := [armExt32 false n .X16 x]) hc
    refine eventually_trans _ _ _ _ (armExt32_wp false hn0 hn32 .X16 x s v hvx k hpair.1) ?_
    rintro ⟨s₁, a⟩ (⟨ha, rfl⟩ | hf)
    · dsimp only at ha; subst ha
      have hrun1 :=
        hk _ (frame_wr .X16 ((v.setWidth 32).setWidth 64) List.mem_cons_self maskNone) rfl
      simp only [hcond, Bool.false_eq_true, ↓reduceIte,
        emitClean_cons, emitClean_nil, List.length_cons, List.length_nil] at hrun1
      have hx16 :
          ((wr s .X16 ((v.setWidth 32).setWidth 64)).regs.getXReg .X16).toBitVec.setWidth 32 =
          v.setWidth 32 := by
        rw [← get_reg, get_wr_same, BitVec.setWidth_setWidth_of_le _ (by decide),
          BitVec.setWidth_eq]
      have hv0 : (v.setWidth 32 == 0#32) = (v == 0#n) := by
        simpa [BitVec.setWidth_zero] using setWidth32_eq_iff hn32 v 0#n
      refine eval_cbz_cbnz .W32 isNz .X16 l hpair.2 hl ⟨fun ht => ?_, fun hf => ?_⟩
      · refine hrun1.1 ?_; rw [hco]
        cases isNz <;> dsimp only at ht ⊢
        · rw [← hv0]; simpa [RegWidth.bits, hx16] using ht
        · simpa [RegWidth.bits, hx16, hv0, bne] using ht
      · have hnext : armMach.Run h (k + (0 + 1 + 1))
            (wr s .X16 ((v.setWidth 32).setWidth 64)) post := by
          refine hrun1.2 ?_; rw [hco]
          cases isNz <;> dsimp only at hf ⊢
          · rw [← hv0]; simpa [RegWidth.bits, hx16] using hf
          · simpa [RegWidth.bits, hx16, hv0, bne] using hf
        simpa [Nat.add_assoc] using hnext
    · exact False.elim hf
  rcases hn with rfl | rfl | rfl | rfl
  · exact run816 (.inl rfl)
  · exact run816 (.inr rfl)
  · dsimp only [armCmpZeroCbIns] at hc hrun
    simp only [Nat.reduceBEq, Bool.true_or, ↓reduceIte, armWidthOf,
      emitClean_cons, emitClean_nil, List.length_singleton] at hc hrun
    exact eval_cbz_cbnz .W32 isNz x l hc hl
      ⟨fun ht => hrun.1 (by rw [hco]; rwa [RegWidth.bits, hvx] at ht),
       fun hf => hrun.2 (by rw [hco]; rwa [RegWidth.bits, hvx] at hf)⟩
  · dsimp only [armCmpZeroCbIns] at hc hrun
    simp only [Nat.reduceBEq, Bool.or_true, ↓reduceIte, armWidthOf,
      emitClean_cons, emitClean_nil, List.length_singleton] at hc hrun
    exact eval_cbz_cbnz .W64 isNz x l hc hl
      ⟨fun ht => hrun.1 (by rw [hco]; rwa [RegWidth.bits, hvx] at ht),
       fun hf => hrun.2 (by rw [hco]; rwa [RegWidth.bits, hvx] at hf)⟩

private theorem armCmpZero_run_tb {h : Host} {k j : Nat} {co : CmpOp} {n : Nat} {x : XReg}
    {l : Sym} {v : BitVec n} {s : MachineData} {post : MachineState → Prop} (isNz : Bool)
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (hvx : (s.regs.getXReg x).toBitVec.setWidth n = v)
    (hc : (emitClean [armIselInsI (w := armWidthOf n) (if isNz then
      .TBNZ (zr x (armWidthOf n)) (n - 1) (.label l)
      else .TBZ (zr x (armWidthOf n)) (n - 1) (.label l))]).IsInfixAt (armMach.prog h) k)
    (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] maskNone → s'.dmem = s.dmem →
      (co.evalBits v 0#n = true → armMach.Run h j s' post) ∧
      (co.evalBits v 0#n = false → armMach.Run h (k + 1) s' post))
    (hco : ∀ (_ : 0 < n), co.evalBits v 0#n =
      if isNz then v.getLsbD (n - 1) else !v.getLsbD (n - 1)) :
    armMach.Run h k s post := by
  letI := h
  simp only [emitClean_cons, emitClean_nil] at hc
  have hrun :=
    hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone) rfl
  have hn0 : 0 < n := by rcases hn with rfl | rfl | rfl | rfl <;> decide
  have hnw : n ≤ (armWidthOf n).bits := by rcases hn with rfl | rfl | rfl | rfl <;> decide
  have hnlt : n - 1 < n := Nat.sub_lt hn0 Nat.zero_lt_one
  have hblt : n - 1 < (armWidthOf n).bits := Nat.lt_of_lt_of_le hnlt hnw
  have hbit : ((s.regs.getXReg x).toBitVec.setWidth (armWidthOf n).bits).getLsbD (n - 1) =
      v.getLsbD (n - 1) := by
    rw [← hvx, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      decide_eq_true hblt, decide_eq_true hnlt, Bool.true_and]
  refine eval_tbz_tbnz (armWidthOf n) isNz x (n - 1) l hblt hc hl
    ⟨fun ht => hrun.1 ?_, fun hf => hrun.2 ?_⟩
  · rw [hco hn0]; cases isNz <;> simpa only [hbit, ↓reduceIte, Bool.false_eq_true] using ht
  · rw [hco hn0]; cases isNz <;> simpa only [hbit, ↓reduceIte, Bool.false_eq_true] using hf

theorem armCmpZeroJcc_spec {h : Host} {k j : Nat} {co : CmpOp} {n : Nat} {r : Reg} {l : Sym}
    {c : List Directive} {clob : FlagMask} {v : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armGpr.cmpZeroJcc co n r l = some (c, clob))
    (hc : c.IsInfixAt (armMach.prog h) k) (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (hv : GprHolds (armMach.getGpr s r) (.bits n) v)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] clob → s'.dmem = s.dmem →
      (co.evalBits v 0#n = true → armMach.Run h j s' post) ∧
      (co.evalBits v 0#n = false → armMach.Run h (k + c.length) s' post)) :
    armMach.Run h k s post := by
  letI := h
  obtain ⟨⟨insns, cl'⟩, hcins, rfl, rfl⟩ := Option.map_eq_some_iff.mp hins
  delta armCmpZeroJccIns at hcins
  have hn_mem : ¬(![8, 16, 32, 64].contains n) = true := fun hb => by
    rw [ite_eq_left hb] at hcins; cases hcins
  rw [ite_eq_right hn_mem] at hcins
  have hn_mem' : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 :=
    mem_armWidths (List.contains_iff_mem.mp (not_not_eq_true hn_mem))
  have hle64 : n ≤ 64 := by rcases hn_mem' with rfl | rfl | rfl | rfl <;> decide
  cases r with
  | SP => simp at hcins
  | reg x =>
    have hvx : (s.regs.getXReg x).toBitVec.setWidth n = v := by
      simpa [GprHolds, armMach, get_reg, hle64] using hv
    cases co with
    | eq =>
      rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
      exact armCmpZero_run_cb false hn_mem' hvx hc hl hk rfl
    | ne =>
      rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
      exact armCmpZero_run_cb true hn_mem' hvx hc hl hk rfl
    | ule =>
      rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
      exact armCmpZero_run_cb false hn_mem' hvx hc hl hk (cmp_ule_zero v)
    | ugt =>
      rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
      exact armCmpZero_run_cb true hn_mem' hvx hc hl hk (cmp_ugt_zero v)
    | slt =>
      rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
      simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hk
      exact armCmpZero_run_tb true hn_mem' hvx hc hl hk (fun hn0 => bv_slt_zero_eq_getLsbD hn0 v)
    | sge =>
      rcases Prod.mk.inj (Option.some.inj hcins) with ⟨rfl, rfl⟩
      simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hk
      exact armCmpZero_run_tb false hn_mem' hvx hc hl hk fun hn0 => by
        have hneg := CmpOp.neg_evalBits .slt v 0#n
        have hslt : CmpOp.slt.evalBits v 0#n = v.getLsbD (n - 1) := bv_slt_zero_eq_getLsbD hn0 v
        simpa only [CmpOp.neg, hslt, ↓reduceIte, Bool.false_eq_true] using hneg
    | _ => dsimp only at hcins; cases hcins

/-- `armMach.Run` specification for `armCmpZeroZextJcc` under `AbiGprHolds`. -/
theorem armCmpZeroZextJcc_spec {h : Host} {k j : Nat} {isZext : Bool} {co : CmpOp} {n : Nat}
    {r : Reg} {l : Sym} {c : List Directive} {clob : FlagMask} {v : BitVec n}
    {s : MachineData} {post : MachineState → Prop}
    (hins : armCmpZeroZextJcc isZext co n r l = some (c, clob))
    (hc : c.IsInfixAt (armMach.prog h) k) (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (hv : if isZext then AbiGprHolds (armMach.getGpr s r) (.bits n) v
          else GprHolds (armMach.getGpr s r) (.bits n) v)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] clob → s'.dmem = s.dmem →
      (co.evalBits v 0#n = true → armMach.Run h j s' post) ∧
      (co.evalBits v 0#n = false → armMach.Run h (k + c.length) s' post)) :
    armMach.Run h k s post := by
  letI := h
  have hv_gpr : GprHolds (armMach.getGpr s r) (.bits n) v := by
    cases isZext; exact hv; exact AbiGprHolds.toGprHolds (by simpa using hv)
  have fallback : armCmpZeroJcc co n r l = some (c, clob) → armMach.Run h k s post := fun hf =>
    armCmpZeroJcc_spec hf hc hl hv_gpr hk
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hins
  delta armCmpZeroZextJccIns at hci
  by_cases hcond : (isZext && (n == 8 || n == 16)) = true
  · simp only [hcond, ↓reduceIte] at hci
    have hisZ : isZext = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1
    subst hisZ
    have h816 : n = 8 ∨ n = 16 := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond; exact hcond.2
    have hn32 : n ≤ 32 := by rcases h816 with rfl | rfl <;> decide
    cases r with
    | SP => exact fallback (emitCleanPair_eq_some.mpr ⟨ci, hci, rfl⟩)
    | reg x =>
      have hx32 := armAbi32 hn32 hv
      have run_cb (isNz : Bool)
          (hco : co.evalBits v 0#n = if isNz then (v != 0#n) else (v == 0#n))
          (heq : ci = [armIselInsI (w := .W32) (if isNz then .CBNZ (zr x .W32) (.label l)
            else .CBZ (zr x .W32) (.label l))]) (hcl : clob = maskNone) :
          armMach.Run h k s post := by
        subst heq hcl
        simp only [emitClean_cons, emitClean_nil, List.length_singleton] at hc hk
        have hrun := hk s (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone)
          rfl
        have hv0 : (v.setWidth 32 == 0#32) = (v == 0#n) := by
          simpa [BitVec.setWidth_zero] using setWidth32_eq_iff hn32 v 0#n
        refine eval_cbz_cbnz .W32 isNz x l hc hl ⟨fun ht => hrun.1 ?_, fun hf => hrun.2 ?_⟩
        · rw [hco]; cases isNz <;> simpa only [RegWidth.bits, hx32, hv0, bne] using ht
        · rw [hco]; cases isNz <;> simpa only [RegWidth.bits, hx32, hv0, bne] using hf
      cases co
      case eq =>
        have hp := Prod.mk.inj (Option.some.inj hci)
        exact run_cb false rfl hp.1.symm hp.2.symm
      case ne =>
        have hp := Prod.mk.inj (Option.some.inj hci)
        exact run_cb true rfl hp.1.symm hp.2.symm
      case ule =>
        have hp := Prod.mk.inj (Option.some.inj hci)
        exact run_cb false (cmp_ule_zero v) hp.1.symm hp.2.symm
      case ugt =>
        have hp := Prod.mk.inj (Option.some.inj hci)
        exact run_cb true (cmp_ugt_zero v) hp.1.symm hp.2.symm
      all_goals exact fallback (emitCleanPair_eq_some.mpr ⟨ci, hci, rfl⟩)
  · rw [ite_eq_right hcond] at hci
    exact fallback (emitCleanPair_eq_some.mpr ⟨ci, hci, rfl⟩)

/-! ## 2c. Fused Load + Zero-Compare Branch (`armCmpZeroMemJcc`, `armCmpZeroMemZextIdxJcc`) -/

/-- `armLoadTailIns` into `.X17`: the loaded `va` is zero-extended in `.X17` and only scratch
registers change. -/
private theorem armLoadTailX17_wp [Host] {n : Nat} {setup : List Instr} {addr : AddrExpr}
    {effAddr : BitVec 64} {lc : List Instr} {cl : FlagMask} {va : BitVec n} {s : MachineData}
    (hnoSp : ∃ rx, addr.base = .low (.reg rx) .W64)
    (hwpSetup : _root_.Program.wp (emitClean setup) (fun s' =>
      (∀ [Kraken.Labels] p, addr.eval s' p = (effAddr, s')) ∧ s'.dmem = s.dmem ∧
        armMach.Frame armCondReads s s' [.reg .X16] [] maskNone) (fun _ _ => False) s)
    (hc : armLoadTailIns (.bits n) (.reg .X17) setup addr = some (lc, cl))
    (hv : loadVal (armMach.mem s) (.bits n) effAddr = some va) :
    _root_.Program.wp (emitClean lc) (fun s' =>
      AbiGprHolds (armMach.getGpr s' (.reg .X17)) (.bits n) va ∧ s'.dmem = s.dmem ∧
        armMach.Frame armCondReads s s' armScratch [] maskNone) (fun _ _ => False) s := by
  simp only [armLoadTailIns, bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at hc
  rcases hc with ⟨dir, hdir, rfl, rfl⟩
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine armWp_append hwpSetup fun s₁ ⟨heval, hdm₁, hfr₁⟩ => ?_
  refine armWp_mono (armLoadDir_wp hdir hnoSp heval (by simpa [armMach, hdm₁] using hv)) ?_
  rintro _ ⟨w64, rfl, hw⟩
  exact ⟨by simpa [armMach, get_wr_same] using hw, hdm₁,
    armFrame_scratch2 hfr₁ (frame_wr .X17 _ List.mem_cons_self maskNone)⟩

private theorem armLoadX17_wp [Host] {n : Nat} {a : AddrArg Reg} {lc : List Instr}
    {cl : FlagMask} {va : BitVec n} {s : MachineData}
    (hc : armLoadIns (.bits n) (.reg .X17) a = some (lc, cl))
    (haregs : ∀ r ∈ a.regs, r ∉ armScratch)
    (hv : loadVal (armMach.mem s) (.bits n) (a.eval (get s)) = some va) :
    _root_.Program.wp (emitClean lc) (fun s' =>
      AbiGprHolds (armMach.getGpr s' (.reg .X17)) (.bits n) va ∧ s'.dmem = s.dmem ∧
        armMach.Frame armCondReads s s' armScratch [] maskNone) (fun _ _ => False) s := by
  obtain ⟨⟨lc', cl', _, _⟩, hc', hEq⟩ := Option.map_eq_some_iff.mp hc
  simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
  dsimp only [armLoadAddrScrIns] at hc'
  cases hsc : armMemScale (.bits n) with
  | none => simp [hsc] at hc'
  | some scale =>
    simp only [hsc, bind, Option.bind_some] at hc'
    obtain ⟨hva, hc'⟩ := of_ite_not_none hc'
    have hsetup := armSetupAddrScr2_wp [] none scale a s haregs hva (scrOk_nil s) trivial
    generalize armSetupAddrScr2 [] none scale a = res at hc' hsetup
    rcases res with ⟨setup, addr, scr1, sa1⟩
    rcases hsetup with ⟨hnoSp, hwpSetup⟩
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hc'
    rcases hc' with ⟨⟨ci', cl''⟩, htail, rfl, rfl, -, -⟩
    exact armLoadTailX17_wp hnoSp
      (armWp_mono hwpSetup fun _ ⟨h1, _, _, h4, _, h6, _⟩ => ⟨h1, h4, h6⟩) htail hv

private theorem armLoadZextIdxX17_wp [Host] {n : Nat} {base idx : Reg} {sc : AddrScale}
    {disp : Int64} {lc : List Instr} {cl : FlagMask} {va : BitVec n} {vb : BitVec 64}
    {vi : BitVec 32} {s : MachineData}
    (hc : armLoadZextIdxIns (.bits n) (.reg .X17) base idx sc disp = some (lc, cl))
    (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hv : loadVal (armMach.mem s) (.bits n) (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) =
      some va) :
    _root_.Program.wp (emitClean lc) (fun s' =>
      AbiGprHolds (armMach.getGpr s' (.reg .X17)) (.bits n) va ∧ s'.dmem = s.dmem ∧
        armMach.Frame armCondReads s s' armScratch [] maskNone) (fun _ _ => False) s := by
  obtain ⟨⟨lc', cl', _, _⟩, hc', hEq⟩ := Option.map_eq_some_iff.mp hc
  simp only [Prod.mk.injEq] at hEq; obtain ⟨rfl, rfl⟩ := hEq
  dsimp only [armLoadZextIdxAddrScrIns] at hc'
  cases hsc : armMemScale (.bits n) with
  | none => simp [hsc] at hc'
  | some scale =>
    simp only [hsc, bind, Option.bind_some, Option.bind_eq_some_iff] at hc'
    rcases hc' with ⟨⟨setup, addr, scr1, sa1⟩, hsa2, hc2⟩
    rcases base with rb | _ <;> rcases idx with ri | _ <;>
      (try dsimp only [armSetupAddrZextScr2] at hsa2) <;> try simp at hsa2
    rcases hsa2 with ⟨hva, hsa2⟩
    have hrb : (s.regs.getXReg rb).toBitVec = vb := by
      simpa [GprHolds, armMach, get_reg] using hvb.2
    have hri : (s.regs.getXReg ri).toBitVec.setWidth 32 = vi := by
      simpa [GprHolds, armMach, get_reg] using hvi.2
    have hsetup := armSetupIdxDispAddrScr_wp [] none true scale rb ri sc disp s
      (xreg_ne_scratch_of_not_mem hidx).1 hva (scrOk_nil s) trivial
    rw [hsa2, hrb, hri] at hsetup
    rcases hsetup with ⟨hnoSp, hwpSetup⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hc2
    rcases hc2 with ⟨⟨ci', cl''⟩, htail, rfl, rfl, -, -⟩
    exact armLoadTailX17_wp hnoSp
      (armWp_mono hwpSetup fun _ ⟨h1, _, _, h4, _, h6, _⟩ => ⟨h1, h4, h6⟩) htail hv

/-- `armMach.Run` specification for `armCmpZeroMemJccTail` given a load `ld` leaving the
zero-extended `va` in `.X17` and changing only scratch registers. -/
private theorem armCmpZeroMemJccTail_spec {h : Host} {k j : Nat} {co : CmpOp} {n : Nat}
    {ld : Option (List Instr × FlagMask)} {l : Sym} {c : List Directive} {clob : FlagMask}
    {va : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hins : emitCleanPair (armCmpZeroMemJccTail co n ld l) = some (c, clob))
    (hld : ∀ lc cl, ld = some (lc, cl) → @_root_.Program.wp h (emitClean lc) (fun s' =>
      AbiGprHolds (armMach.getGpr s' (.reg .X17)) (.bits n) va ∧ s'.dmem = s.dmem ∧
        armMach.Frame armCondReads s s' armScratch [] maskNone) (fun _ _ => False) s)
    (hc : c.IsInfixAt (armMach.prog h) k) (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] clob → s'.dmem = s.dmem →
      (co.evalBits va 0#n = true → armMach.Run h j s' post) ∧
      (co.evalBits va 0#n = false → armMach.Run h (k + c.length) s' post)) :
    armMach.Run h k s post := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hins
  delta armCmpZeroMemJccTail at hci
  by_cases hbw : (!(n == 8 || n == 16)) = true
  · rw [ite_eq_left hbw] at hci; cases hci
  · rw [ite_eq_right hbw] at hci
    obtain ⟨⟨lc, cl0⟩, hldEq, hci⟩ := Option.bind_eq_some_iff.mp hci
    rcases lc with _ | ⟨li, _ | _⟩ <;> dsimp only at hci <;> try (cases hci; done)
    obtain ⟨⟨bc, cl⟩, hbc, hci⟩ := Option.bind_eq_some_iff.mp hci
    simp only [Option.some.injEq, Prod.mk.injEq] at hci
    obtain ⟨rfl, rfl⟩ := hci
    rw [emitClean_cons] at hc hk
    obtain ⟨hc1, hc2⟩ := List.IsInfixAt.append (a := [Kraken.Directive.instr li]) hc
    refine armFallsTo_of_wp (h := h) (k := k)
      (Q := fun s' => AbiGprHolds (armMach.getGpr s' (.reg .X17)) (.bits n) va ∧ s'.dmem = s.dmem)
      (armWp_mono (hld _ _ hldEq) fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩)
      hc1 fun s₁ ⟨habi, hdm₁⟩ hfr₁ => ?_
    refine armCmpZeroZextJcc_spec (isZext := true) (emitCleanPair_eq_some.mpr ⟨bc, hbc, rfl⟩)
      hc2 hl habi fun s' hfr hdm => ?_
    have hk' := hk s' ((hfr₁.trans hfr).weaken (fun _ hx => (List.mem_append.mp hx).elim id id)
      (fun v => v.elim) (by simp [maskNone])) (hdm.trans hdm₁)
    simpa [Nat.add_assoc, Nat.add_comm 1, emitClean] using hk'

/-- `GprTargetHooksExt.cmpZeroMemJcc_spec` for `armCmpZeroMemJcc` (`ldrb`/`ldrh` + `CBZ`/`TBZ`). -/
theorem armCmpZeroMemJcc_spec {h : Host} {k j : Nat} {co : CmpOp} {w : Nat} {a : AddrArg Reg}
    {l : Sym} {c : List Directive} {clob : FlagMask} {va : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armCmpZeroMemJcc co w a l = some (c, clob))
    (hc : c.IsInfixAt (armMach.prog h) k) (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (hargs : ∀ r ∈ a.regs, r ∉ armScratch)
    (hload : loadVal (armMach.mem s) (.bits w) (a.eval (armMach.getGpr s)) = some va)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] clob → s'.dmem = s.dmem →
      (co.evalBits va 0#w = true → armMach.Run h j s' post) ∧
      (co.evalBits va 0#w = false → armMach.Run h (k + c.length) s' post)) :
    armMach.Run h k s post :=
  armCmpZeroMemJccTail_spec hins (fun _ _ hld => armLoadX17_wp hld hargs hload) hc hl hk

/-- `GprTargetHooksExt.cmpZeroMemZextIdxJcc_spec` for `armCmpZeroMemZextIdxJcc`. -/
theorem armCmpZeroMemZextIdxJcc_spec {h : Host} {k j : Nat} {co : CmpOp} {w : Nat}
    {rb ri : Reg} {sc : AddrScale} {disp : Int64} {l : Sym} {c : List Directive}
    {clob : FlagMask} {va : BitVec w} {vb : BitVec 64} {vi : BitVec 32} {s : MachineData}
    {post : MachineState → Prop}
    (hins : armCmpZeroMemZextIdxJcc co w rb ri sc disp l = some (c, clob))
    (hc : c.IsInfixAt (armMach.prog h) k) (hl : armMach.labelAddr h l = armMach.addrOf h j)
    (hrb : rb ∉ armScratch) (hri : ri ∉ armScratch)
    (hvb : GprHolds (armMach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s ri) (.bits 32) vi)
    (hload : loadVal (armMach.mem s) (.bits w)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hk : ∀ s', armMach.Frame armCondReads s s' armScratch [] clob → s'.dmem = s.dmem →
      (co.evalBits va 0#w = true → armMach.Run h j s' post) ∧
      (co.evalBits va 0#w = false → armMach.Run h (k + c.length) s' post)) :
    armMach.Run h k s post :=
  armCmpZeroMemJccTail_spec hins
    (fun _ _ hld => armLoadZextIdxX17_wp hld hrb hri hvb hvi hload) hc hl hk

/-! ## 3. Fused Memory-Operand Compare (`armCmpMem`) Specification -/

/-- Label-freedom for `armCmpMem`. -/
theorem armCmpMem_noLab {o : CmpOp} {n : Nat} {a : AddrArg Reg}
    {pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool}
    {c : List Directive} {clob : FlagMask}
    (hc : armCmpMem o n a pb dst = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab hc l

/-- The swapped-condition form never reports reusable flags (`armCmpMemFlagsOut`). -/
private theorem armCmpMemFlagsOut_swapped {o : CmpOp} {n : Nat}
    {pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool}
    (hsw : armCmpMemSwapped o dst = true) : armCmpMemFlagsOut o n pb dst = none := by
  cases dst with
  | vec v => exact v.elim
  | gpr r => delta armCmpMemSwapped at hsw; cases hsw
  | flag cf =>
    delta armCmpMemSwapped at hsw; dsimp only at hsw
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hsw
    delta armCmpMemFlagsOut; dsimp only
    simp [hsw.1]

/-- Reversed `SUBS zr, rb, x17` sets `subs (y - x) y x`. -/
private theorem armSubsRev_wp [Host] (w : RegWidth) {rb : XReg} {x y : BitVec w.bits}
    {s s₃ : MachineData}
    (hy : (s₃.regs.getXReg rb).toBitVec.setWidth w.bits = y)
    (hx : (s₃.regs.getXReg .X17).toBitVec.setWidth w.bits = x)
    (hd₃ : s₃.dmem = s.dmem) (hfr₃ : armMach.Frame armCondReads s s₃ armScratch [] maskNone) :
    _root_.Program.wp (emitClean [armIselInsI (.SUBS_s (xzr w) (zr rb w) (sh .X17))])
      (fun sx => sx.regs = s₃.regs ∧ sx.status = StatusFlags.subs (y - x) y x ∧
        sx.dmem = s.dmem ∧
        armMach.Frame armCondReads s sx armScratch [] maskNZCV) (fun _ _ => False) s₃ :=
  armSubsReg_wp w hy hx hd₃ hfr₃

/-- Reversed compare `pb - x17` (`armCmpMemSwapSeq`) decides `o.evalBits va vb` under
`armCmpCond o.swap` (`o.swap.evalBits vb va = o.evalBits va vb`). -/
private theorem armCmpMemSwapSeq_wp [Host] {o : CmpOp} {n : Nat}
    {pb : PArg Reg Empty ArmCond (.bits n)} {sq : List Instr} {va vb : BitVec n}
    {s s₂ : MachineData}
    (hsq : armCmpMemSwapSeq (armIsSignedCmp o) n pb = some sq)
    (hn : (n = 8 ∨ n = 16) ∨ (n = 32 ∨ n = 64))
    (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (h17a : n = 8 ∨ n = 16 → (s₂.regs.getXReg .X17).toBitVec.setWidth 32 =
      if armIsSignedCmp o then va.signExtend 32 else va.setWidth 32)
    (h17b : n = 32 ∨ n = 64 → (s₂.regs.getXReg .X17).toBitVec.setWidth n = va)
    (hkeep : ∀ x, x ≠ .X16 → x ≠ .X17 → s₂.regs.getXReg x = s.regs.getXReg x)
    (hdm₂ : s₂.dmem = s.dmem) (hfr₂ : armMach.Frame armCondReads s s₂ armScratch [] maskNone) :
    _root_.Program.wp (emitClean sq) (fun sx =>
      (armCmpCond o.swap).interp sx.status = o.evalBits va vb ∧ sx.dmem = s.dmem ∧
      armMach.Frame armCondReads s sx armScratch [] maskNZCV ∧
      ((∃ rb, pb = .gpr (.reg rb)) → (n = 32 ∨ n = 64) →
        sx.regs.getXReg .X16 = s₂.regs.getXReg .X16))
      (fun _ _ => False) s₂ := by
  generalize hsg : armIsSignedCmp o = sgn at hsq h17a
  have hev816 : ∀ (_ : n = 8 ∨ n = 16) {st : StatusFlags},
      st = StatusFlags.subs ((if sgn then vb.signExtend 32 else vb.setWidth 32) -
        (if sgn then va.signExtend 32 else va.setWidth 32))
        (if sgn then vb.signExtend 32 else vb.setWidth 32)
        (if sgn then va.signExtend 32 else va.setWidth 32) →
      (armCmpCond o.swap).interp st = o.evalBits va vb := fun hw {st} hst => by
    rw [hst, armCmpCond_subs (Or.inl rfl), CmpOp.swap_evalBits]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact cmp_subword_unsigned hw o hsg va vb
    · simp only [↓reduceIte]; exact cmp_subword_signed hw o hsg va vb
  have hev3264 : ∀ (_ : n = 32 ∨ n = 64) {st : StatusFlags},
      st = StatusFlags.subs (vb - va) vb va → (armCmpCond o.swap).interp st = o.evalBits va vb :=
    fun hw {st} hst => by rw [hst, armCmpCond_subs hw, CmpOp.swap_evalBits]
  have hfrX16 : ∀ v, armMach.Frame armCondReads s (wr s₂ .X16 v) armScratch [] maskNone :=
    fun v => armFrame_scratch_trans hfr₂ (frame_wr .X16 v x16_mem_scratch maskNone)
  have h16v : ∀ (v : BitVec 32), ((wr s₂ .X16 (v.setWidth 64)).regs.getXReg .X16).toBitVec.setWidth
      (RegWidth.W32).bits = v := fun v => by
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  have h17k : ∀ v m, ((wr s₂ .X16 v).regs.getXReg .X17).toBitVec.setWidth m =
      (s₂.regs.getXReg .X17).toBitVec.setWidth m := fun v m => by
    simp [Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide : XReg.X16 ≠ .X17)]
  cases pb with
  | vec v => exact v.elim
  | gpr r => cases r with
    | SP => delta armCmpMemSwapSeq at hsq; cases hsq
    | reg rb =>
      have hne : rb ≠ .X16 ∧ rb ≠ .X17 := by
        simpa using ne_of_not_mem_armScratch (hgb (.reg rb) List.mem_cons_self)
      have hrb : (s₂.regs.getXReg rb).toBitVec.setWidth n = vb := by
        rw [hkeep rb hne.1 hne.2]
        delta Machine.PArgHolds GprHolds at hpb; dsimp only at hpb
        simpa [get_reg] using hpb.2
      rcases hn with hw | hw
      · have hb : (n == 8 || n == 16) = true := by rcases hw with rfl | rfl <;> rfl
        have hn0 : 0 < n := by rcases hw with rfl | rfl <;> decide
        have hn32 : n ≤ 32 := by rcases hw with rfl | rfl <;> decide
        delta armCmpMemSwapSeq at hsq
        simp only [hb, ↓reduceIte, Option.some.injEq] at hsq; subst hsq
        rw [emitClean_cons]
        refine armWp_cons (armExt32_wp sgn hn0 hn32 .X16 rb s₂ vb hrb) ?_
        rintro s₃ rfl
        exact armWp_mono (armSubsRev_wp .W32 (h16v _) ((h17k _ _).trans (h17a hw)) hdm₂
          (hfrX16 _)) fun _ ⟨_, hst, hdm, hfr⟩ => ⟨hev816 hw hst, hdm, hfr, fun _ hn => by
            rcases hw with h | h <;> rcases hn with h' | h' <;> cases (h.symm.trans h')⟩
      · have hb : (n == 8 || n == 16) = false := by rcases hw with rfl | rfl <;> rfl
        delta armCmpMemSwapSeq at hsq
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsq
        subst hsq
        rcases hw with rfl | rfl
        · exact armWp_mono (armSubsRev_wp .W32 hrb (h17b (Or.inl rfl)) hdm₂ hfr₂)
            fun _ ⟨hrg, hst, hdm, hfr⟩ =>
              ⟨hev3264 (Or.inl rfl) hst, hdm, hfr, fun _ _ => congrArg (·.getXReg .X16) hrg⟩
        · exact armWp_mono (armSubsRev_wp .W64 hrb (h17b (Or.inr rfl)) hdm₂ hfr₂)
            fun _ ⟨hrg, hst, hdm, hfr⟩ =>
              ⟨hev3264 (Or.inr rfl) hst, hdm, hfr, fun _ _ => congrArg (·.getXReg .X16) hrg⟩
  | imm cb =>
    rw [show cb = vb from hpb] at hsq
    rcases hn with hw | hw
    · have hb : (n == 8 || n == 16) = true := by rcases hw with rfl | rfl <;> rfl
      delta armCmpMemSwapSeq at hsq; simp only [hb, ↓reduceIte, Option.some.injEq] at hsq; subst hsq
      rw [emitClean_append]
      refine armWp_append (armMovImm_wp .X16
        ((if sgn then vb.signExtend 32 else vb.setWidth 32).setWidth 64) s₂) ?_
      rintro s₃ rfl
      exact armWp_mono (armSubsRev_wp .W32 (h16v _) ((h17k _ _).trans (h17a hw)) hdm₂
        (hfrX16 _)) fun _ ⟨_, hst, hdm, hfr⟩ =>
          ⟨hev816 hw hst, hdm, hfr, fun ⟨_, h⟩ => by cases h⟩
    · have hb : (n == 8 || n == 16) = false := by rcases hw with rfl | rfl <;> rfl
      delta armCmpMemSwapSeq at hsq
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsq
      subst hsq
      rw [emitClean_append]
      refine armWp_append (armMovImm_wp .X16 (vb.setWidth 64) s₂) ?_
      rintro s₃ rfl
      rcases hw with rfl | rfl
      · exact armWp_mono (armSubsRev_wp .W32 (y := vb) (x := va) (by simp [BitVec.setWidth_eq])
          ((h17k _ _).trans (h17b (Or.inl rfl))) hdm₂ (hfrX16 _))
          fun _ ⟨_, hst, hdm, hfr⟩ =>
            ⟨hev3264 (Or.inl rfl) hst, hdm, hfr, fun ⟨_, h⟩ => by cases h⟩
      · exact armWp_mono (armSubsRev_wp .W64 (y := vb) (x := va) (by simp [BitVec.setWidth_eq])
          ((h17k _ _).trans (h17b (Or.inr rfl))) hdm₂ (hfrX16 _))
          fun _ ⟨_, hst, hdm, hfr⟩ =>
            ⟨hev3264 (Or.inr rfl) hst, hdm, hfr, fun ⟨_, h⟩ => by cases h⟩

/-- Label-freedom for `armCmpMemZextIdx`. -/
theorem armCmpMemZextIdx_noLab {o : CmpOp} {n : Nat} {base idx : Reg} {sc : AddrScale}
    {disp : Int64} {pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool}
    {c : List Directive} {clob : FlagMask}
    (hc : armCmpMemZextIdx o n base idx sc disp pb dst = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab hc l

private theorem ite_some_true_eq {b lf : Bool}
    (h : (if b = true then some true else none) = some lf) : lf = true := by
  cases b with | false => cases h | true => exact (Option.some.inj h).symm

private theorem armCmpMemFlagsOut_eq_true {o : CmpOp} {n : Nat}
    {pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool} {lf : Bool}
    (hfl : armCmpMemFlagsOut o n pb dst = some lf) : lf = true := by
  delta armCmpMemFlagsOut at hfl
  by_cases h1 : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left h1] at hfl; cases hfl
  rw [ite_eq_right h1] at hfl
  by_cases h2 : ((n == 8 || n == 16) && !armIsSignedCmp o) = true
  · rw [ite_eq_left h2] at hfl; cases hfl
  rw [ite_eq_right h2] at hfl
  exact ite_some_true_eq hfl

private theorem armCmpMemFlagsOut_signed_of_816 {o : CmpOp} {n : Nat}
    {pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool} {lf : Bool}
    (hw : n = 8 ∨ n = 16) (hfl : armCmpMemFlagsOut o n pb dst = some lf) :
    armIsSignedCmp o = true := by
  cases hs : armIsSignedCmp o
  · exfalso; delta armCmpMemFlagsOut at hfl
    have hc : [8, 16, 32, 64].contains n = true := by rcases hw with rfl | rfl <;> rfl
    have h816 : (n == 8 || n == 16) = true := by rcases hw with rfl | rfl <;> rfl
    rw [hc, h816, hs] at hfl; cases hfl
  · rfl

private theorem armCmpMem_sub3264 {o : CmpOp} {n : Nat} {va vb : BitVec n} {sx : MachineData}
    (hw : n = 32 ∨ n = 64) (hst : sx.status = StatusFlags.subs (va - vb) va vb) :
    (armCmpCond o).interp sx.status = o.evalBits va vb ∧
    FlagCmpOk armMach armGpr sx va vb false := by
  refine ⟨by rw [hst]; exact armCmpCond_subs hw o va vb, fun co cnd _ hco => ?_⟩
  cases hco; dsimp only [Machine.evalCond, armMach]; rw [hst]
  exact armCmpCond_subs hw co va vb

private theorem armCmpMem_sub816 {o : CmpOp} {n : Nat} {pb : PArg Reg Empty ArmCond (.bits n)}
    {dst : PDst Reg Empty ArmCond .bool} {va vb : BitVec n} {sx : MachineData}
    (hw : n = 8 ∨ n = 16)
    (hst : sx.status = StatusFlags.subs
      ((if armIsSignedCmp o then va.signExtend 32 else va.setWidth 32) -
       (if armIsSignedCmp o then vb.signExtend 32 else vb.setWidth 32))
      (if armIsSignedCmp o then va.signExtend 32 else va.setWidth 32)
      (if armIsSignedCmp o then vb.signExtend 32 else vb.setWidth 32)) :
    (armCmpCond o).interp sx.status = o.evalBits va vb ∧
    (∀ {lf}, armCmpMemFlagsOut o n pb dst = some lf →
      FlagCmpOk armMach armGpr sx (if lf then va else vb) (if lf then vb else va) false) := by
  refine ⟨?_, fun {lf} hfl => ?_⟩
  · rw [hst, armCmpCond_subs (Or.inl rfl)]
    cases hs : armIsSignedCmp o
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact cmp_subword_unsigned hw o hs va vb
    · simp only [↓reduceIte]; exact cmp_subword_signed hw o hs va vb
  · have hsgnT := armCmpMemFlagsOut_signed_of_816 hw hfl
    obtain rfl := armCmpMemFlagsOut_eq_true hfl
    rw [hsgnT] at hst
    intro co cnd _ hco; cases hco; dsimp only [Machine.evalCond, armMach]; rw [hst]
    exact (armCmpCond_subs (Or.inl rfl) co _ _).trans (cmp_subword_signed_32 hw co va vb)

private theorem armCmpMemKeepX16_imm_false {o : CmpOp} {n : Nat} {cb : BitVec n}
    {dst : PDst Reg Empty ArmCond .bool} (hsw : ¬ armCmpMemSwapped o dst = true)
    (hkx : armCmpMemKeepX16 o n (.imm cb) dst = true) :
    (n = 8 ∨ n = 16 → armCmpImmIns? .W32 .X17
      (if armIsSignedCmp o then cb.signExtend 32 else cb.setWidth 32) ≠ none) ∧
    (n = 32 ∨ n = 64 → armCmpImmIns? (armWidthOf n) .X17 cb ≠ none) := by
  delta armCmpMemKeepX16 at hkx
  rw [ite_eq_right hsw] at hkx; dsimp only at hkx
  refine ⟨fun hw hnone => ?_, fun hw hnone => ?_⟩
  · have hb : (n == 8 || n == 16) = true := by rcases hw with rfl | rfl <;> rfl
    rw [ite_eq_left hb, hnone] at hkx; cases hkx
  · have hb : ¬ (n == 8 || n == 16) = true := by rcases hw with rfl | rfl <;> decide
    rw [ite_eq_right hb, hnone] at hkx; cases hkx

private theorem armCmpMemTail_load_wp [Host] {o : CmpOp} {n : Nat} {setup : List Instr}
    {addr : AddrExpr} {effAddr : BitVec 64} {ldDir : Instr} {va : BitVec n}
    {s : MachineData} {keep16 : Bool}
    (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (hnoSp : ∃ rx, addr.base = .low (.reg rx) .W64)
    (hwpSetup : _root_.Program.wp (emitClean setup) (fun s' =>
      (∀ [Kraken.Labels] p, addr.eval s' p = (effAddr, s')) ∧
      (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg .X16] [] maskNone ∧
      (keep16 = true → s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s)
    (hldDir : (if (n == 8 || n == 16) && armIsSignedCmp o then armLoadSextDirI n .X17 addr
      else armLoadDirI (.bits n) .X17 addr) = some ldDir)
    (hload : loadVal (armMach.mem s) (.bits n) effAddr = some va) :
    _root_.Program.wp (emitClean (setup ++ [ldDir])) (fun s₂ =>
      (n = 8 ∨ n = 16 → (s₂.regs.getXReg .X17).toBitVec.setWidth 32 =
        if armIsSignedCmp o then va.signExtend 32 else va.setWidth 32) ∧
      (n = 32 ∨ n = 64 → (s₂.regs.getXReg .X17).toBitVec.setWidth n = va) ∧
      (∀ x, x ≠ .X16 → x ≠ .X17 → s₂.regs.getXReg x = s.regs.getXReg x) ∧
      s₂.dmem = s.dmem ∧ armMach.Frame armCondReads s s₂ armScratch [] maskNone ∧
      (keep16 = true → s₂.regs.getXReg .X16 = s.regs.getXReg .X16))
      (fun _ _ => False) s := by
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine armWp_append hwpSetup ?_
  rintro s₁ ⟨heval, hx16, _, hdmem₁, _, hfr₁, hs16⟩
  have hload₁ : loadVal s₁.dmem (.bits n) effAddr = some va := by
    simpa [armMach, hdmem₁] using hload
  have hfr₁' : armMach.Frame armCondReads s s₁ armScratch [] maskNone :=
    ⟨fun r hr => hfr₁.1 r (fun hm => hr (List.mem_singleton.mp hm ▸ x16_mem_scratch)), hfr₁.2⟩
  cases h816 : ((n == 8 || n == 16) && armIsSignedCmp o)
  · rw [h816] at hldDir; simp only [Bool.false_eq_true, ↓reduceIte] at hldDir
    refine armWp_mono (armLoadDir_wp hldDir hnoSp heval hload₁) ?_
    rintro s₂ ⟨w64, rfl, habi⟩
    refine ⟨fun hw => ?_, fun hw => ?_, fun x hx6 hx7 => ?_, hdmem₁,
      armFrame_scratch_trans hfr₁' (frame_wr .X17 _ x17_mem_scratch maskNone), fun hk => ?_⟩
    · have hsgnF : armIsSignedCmp o = false := by
        cases hs : armIsSignedCmp o
        · rfl
        · exfalso; have hb : (n == 8 || n == 16) = true := by rcases hw with rfl | rfl <;> rfl
          rw [hb, hs] at h816; cases h816
      rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, habi.2, hsgnF]
      exact BitVec.setWidth_setWidth_of_le va (by decide : 32 ≤ 64)
    · rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, habi.2]
      rcases hw with rfl | rfl
      · rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      · exact BitVec.setWidth_eq va
    · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx7.symm]; exact hx16 x hx6
    · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide : XReg.X17 ≠ .X16)]; exact hs16 hk
  · rw [h816] at hldDir; simp only [↓reduceIte] at hldDir
    have hsgn' : armIsSignedCmp o = true := ((Bool.and_eq_true _ _).mp h816).2
    have hse32 : (va.signExtend 64).setWidth 32 = va.signExtend 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend,
        decide_eq_true hi, decide_eq_true (Nat.lt_trans hi (by decide : 32 < 64)), Bool.true_and]
    refine armWp_mono (armLoadSextDir_wp hldDir hnoSp heval hload₁) ?_
    rintro s₂ rfl
    refine ⟨fun _ => ?_, fun hw => ?_, fun x hx6 hx7 => ?_, hdmem₁,
      armFrame_scratch_trans hfr₁' (frame_wr .X17 _ x17_mem_scratch maskNone), fun hk => ?_⟩
    · rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, hsgn']; exact hse32
    · exfalso; have hb : (n == 8 || n == 16) = false := by rcases hw with rfl | rfl <;> rfl
      rw [hb] at h816; cases h816
    · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hx7.symm]; exact hx16 x hx6
    · rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide : XReg.X17 ≠ .X16)]; exact hs16 hk

private theorem armCmpMemTail_imm_wp [Host] {o : CmpOp} {n : Nat}
    {dst : PDst Reg Empty ArmCond .bool} {cmpSeq : List Instr} {va cb : BitVec n}
    {s s₂ : MachineData} {keep16 : Bool}
    (hrw_cases : (n = 8 ∨ n = 16) ∨ (n = 32 ∨ n = 64))
    (hk16 : keep16 = true →
      (∀ r ∈ dst.gprs, r ∉ armScratch) ∧ armCmpMemKeepX16 o n (.imm cb) dst = true)
    (hsw : ¬ armCmpMemSwapped o dst = true)
    (hcmpSeq : (if n == 8 || n == 16 then
      let c32 := if armIsSignedCmp o then cb.signExtend 32 else cb.setWidth 32
      match armCmpImmIns? .W32 .X17 c32 with
      | some cmp => some cmp
      | none => some (armMovImmI .X16 (c32.setWidth 64) ++
          [armIselInsI (.SUBS_s (xzr .W32) (zr .X17 .W32) (sh .X16))])
      else
      match armCmpImmIns? (armWidthOf n) .X17 cb with
      | some cmp => some cmp
      | none => some (armMovImmI .X16 (cb.setWidth 64) ++
          [armIselInsI (.SUBS_s (xzr (armWidthOf n)) (zr .X17 (armWidthOf n)) (sh .X16))])) =
      some cmpSeq)
    (h17a : n = 8 ∨ n = 16 → (s₂.regs.getXReg .X17).toBitVec.setWidth 32 =
      if armIsSignedCmp o then va.signExtend 32 else va.setWidth 32)
    (h17b : n = 32 ∨ n = 64 → (s₂.regs.getXReg .X17).toBitVec.setWidth n = va)
    (hdmem₂ : s₂.dmem = s.dmem)
    (hfr₂ : armMach.Frame armCondReads s s₂ armScratch [] maskNone)
    (hs2_16 : keep16 = true → s₂.regs.getXReg .X16 = s.regs.getXReg .X16) :
    _root_.Program.wp (emitClean cmpSeq) (fun sx =>
      (armCmpCond o).interp sx.status = o.evalBits va cb ∧
      ((∀ {lf}, armCmpMemFlagsOut o n (.imm cb) dst = some lf →
        FlagCmpOk armMach armGpr sx (if lf then va else cb) (if lf then cb else va) false) ∧
        (keep16 = true → sx.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
      sx.dmem = s.dmem ∧ armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s₂ := by
  let sgn := armIsSignedCmp o
  rcases hrw_cases with h816 | h3264
  · have h816b : (n == 8 || n == 16) = true := by rcases h816 with rfl | rfl <;> rfl
    rw [ite_eq_left h816b] at hcmpSeq; dsimp only at hcmpSeq
    have hx17' := h17a h816
    cases hci : armCmpImmIns? .W32 .X17
        (if sgn then cb.signExtend 32 else cb.setWidth 32) with
    | some cmp =>
      dsimp only [sgn] at hci; rw [hci] at hcmpSeq; cases Option.some.inj hcmpSeq
      refine armWp_mono (armCmpImm_regs_wp (Or.inl rfl) .W32 rfl .X17 _ hci s₂) ?_
      rintro s₃ ⟨hrg, hst₃, hdm₃, hfr₃⟩
      rw [hx17'] at hst₃
      obtain ⟨hcc, hfc⟩ := armCmpMem_sub816 (pb := .imm cb) (dst := dst) h816 hst₃
      exact ⟨hcc, ⟨hfc, fun hk => (congrArg (·.getXReg .X16) hrg).trans (hs2_16 hk)⟩,
        hdm₃.trans hdmem₂, armFrame_nzcv fun r hr => (hfr₃.1 r hr).trans (hfr₂.1 r hr)⟩
    | none =>
      dsimp only [sgn] at hci; rw [hci] at hcmpSeq; cases Option.some.inj hcmpSeq
      rw [emitClean_append]
      let c32 := if sgn then cb.signExtend 32 else cb.setWidth 32
      refine armWp_append (armMovImm_wp .X16 (c32.setWidth 64) s₂) ?_
      rintro s₃ rfl
      have hfr₃ := armFrame_scratch_trans hfr₂
        (frame_wr .X16 (c32.setWidth 64) x16_mem_scratch maskNone)
      have h17_3 : ((wr s₂ .X16 (c32.setWidth 64)).regs.getXReg .X17).toBitVec.setWidth
          (RegWidth.W32).bits = if sgn then va.signExtend 32 else va.setWidth 32 := by
        rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide : XReg.X16 ≠ .X17)]; exact hx17'
      have h16_3 : ((wr s₂ .X16 (c32.setWidth 64)).regs.getXReg .X16).toBitVec.setWidth
          (RegWidth.W32).bits = c32 := by
        rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      refine armWp_mono (armSubsReg_wp .W32 h17_3 h16_3 hdmem₂ hfr₃) ?_
      rintro s₄ ⟨_, hst₄, hdm₄, hfr₄⟩
      obtain ⟨hcc, hfc⟩ := armCmpMem_sub816 (pb := .imm cb) (dst := dst) h816 hst₄
      exact ⟨hcc, ⟨hfc, fun hk =>
        absurd hci ((armCmpMemKeepX16_imm_false hsw (hk16 hk).2).1 h816)⟩, hdm₄, hfr₄⟩
  · have hnot816 : ¬ (n == 8 || n == 16) = true := by rcases h3264 with rfl | rfl <;> decide
    rw [ite_eq_right hnot816] at hcmpSeq
    have hrw_bits : (armWidthOf n).bits = n := by rcases h3264 with rfl | rfl <;> rfl
    have hx17' := h17b h3264
    cases hci : armCmpImmIns? (armWidthOf n) .X17 cb with
    | some cmp =>
      rw [hci] at hcmpSeq; cases Option.some.inj hcmpSeq
      refine armWp_mono (armCmpImm_regs_wp h3264 (armWidthOf n) hrw_bits .X17 cb hci s₂) ?_
      rintro s₃ ⟨hrg, hst₃, hdm₃, hfr₃⟩
      rw [hx17'] at hst₃; obtain ⟨hcc, hfc⟩ := armCmpMem_sub3264 (o := o) h3264 hst₃
      exact ⟨hcc, ⟨fun hfl => by obtain rfl := armCmpMemFlagsOut_eq_true hfl; exact hfc,
        fun hk => (congrArg (·.getXReg .X16) hrg).trans (hs2_16 hk)⟩, hdm₃.trans hdmem₂,
        armFrame_nzcv fun r hr => (hfr₃.1 r hr).trans (hfr₂.1 r hr)⟩
    | none =>
      rw [hci] at hcmpSeq; cases Option.some.inj hcmpSeq
      rw [emitClean_append]
      refine armWp_append (armMovImm_wp .X16 (cb.setWidth 64) s₂) ?_
      rintro s₃ rfl
      have hfr₃ := armFrame_scratch_trans hfr₂
        (frame_wr .X16 (cb.setWidth 64) x16_mem_scratch maskNone)
      have h17' : ((wr s₂ .X16 (cb.setWidth 64)).regs.getXReg .X17).toBitVec.setWidth n = va := by
        rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide : XReg.X16 ≠ .X17)]; exact hx17'
      have hpost : ∀ (s₄ : MachineData),
          s₄.status = StatusFlags.subs (va - cb) va cb → s₄.dmem = s.dmem →
          armMach.Frame armCondReads s s₄ armScratch [] maskNZCV →
          (armCmpCond o).interp s₄.status = o.evalBits va cb ∧
          ((∀ {lf}, armCmpMemFlagsOut o n (.imm cb) dst = some lf →
            FlagCmpOk armMach armGpr s₄ (if lf then va else cb) (if lf then cb else va) false) ∧
            (keep16 = true → s₄.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
          s₄.dmem = s.dmem ∧ armMach.Frame armCondReads s s₄ armScratch [] maskNZCV :=
        fun _ hst₄ hdm₄ hfr₄ =>
          let ⟨hcc, hfc⟩ := armCmpMem_sub3264 (o := o) h3264 hst₄
          ⟨hcc, ⟨fun hfl => by obtain rfl := armCmpMemFlagsOut_eq_true hfl; exact hfc,
            fun hk => absurd hci ((armCmpMemKeepX16_imm_false hsw (hk16 hk).2).2 h3264)⟩,
            hdm₄, hfr₄⟩
      rcases h3264 with rfl | rfl
      · have h16' :
            ((wr s₂ .X16 (cb.setWidth 64)).regs.getXReg .X16).toBitVec.setWidth 32 = cb := by
          rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
        exact armWp_mono (armSubsReg_wp .W32 h17' h16' hdmem₂ hfr₃) fun _ ⟨_, hst, hdm, hfr⟩ =>
          hpost _ hst hdm hfr
      · have h16' :
            ((wr s₂ .X16 (cb.setWidth 64)).regs.getXReg .X16).toBitVec.setWidth 64 = cb := by
          rw [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq,
            BitVec.setWidth_eq]
        exact armWp_mono (armSubsReg_wp .W64 h17' h16' hdmem₂ hfr₃) fun _ ⟨_, hst, hdm, hfr⟩ =>
          hpost _ hst hdm hfr

private theorem armCmpMemTail_reg_wp [Host] {o : CmpOp} {n : Nat} {rb : XReg}
    {dst : PDst Reg Empty ArmCond .bool} {va vb : BitVec n} {s s₂ : MachineData} {keep16 : Bool}
    (hrw_cases : (n = 8 ∨ n = 16) ∨ (n = 32 ∨ n = 64))
    (h17a : n = 8 ∨ n = 16 → (s₂.regs.getXReg .X17).toBitVec.setWidth 32 =
      if armIsSignedCmp o then va.signExtend 32 else va.setWidth 32)
    (h17b : n = 32 ∨ n = 64 → (s₂.regs.getXReg .X17).toBitVec.setWidth n = va)
    (hrb' : (s₂.regs.getXReg rb).toBitVec.setWidth n = vb)
    (hdmem₂ : s₂.dmem = s.dmem)
    (hfr₂ : armMach.Frame armCondReads s s₂ armScratch [] maskNone)
    (hs2_16 : keep16 = true → s₂.regs.getXReg .X16 = s.regs.getXReg .X16) :
    _root_.Program.wp (emitClean (if n == 8 || n == 16 then
      [armExtCmpInstrI .W32 .X17 rb (armExtOfNarrow (armIsSignedCmp o) n) .E0]
      else [armIselInsI (.SUBS_s (xzr (armWidthOf n)) (zr .X17 (armWidthOf n)) (sh rb))]))
      (fun sx =>
        (armCmpCond o).interp sx.status = o.evalBits va vb ∧
        ((∀ {lf}, armCmpMemFlagsOut o n (.gpr (.reg rb)) dst = some lf →
          FlagCmpOk armMach armGpr sx (if lf then va else vb) (if lf then vb else va) false) ∧
          (keep16 = true → sx.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
        sx.dmem = s.dmem ∧ armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s₂ := by
  rcases hrw_cases with h816 | h3264
  · have hb : (n == 8 || n == 16) = true := by rcases h816 with rfl | rfl <;> rfl
    rw [ite_eq_left hb, emitClean_cons, emitClean_nil]
    refine armWp_mono (armStatusScratch_after
      (armExtCmpNarrow_wp h816 (armIsSignedCmp o) .X17 rb (h17a h816) hrb') hdmem₂ hfr₂) ?_
    rintro s₄ ⟨hr₄, hst₄, hdm₄, hfr₄⟩
    obtain ⟨hcc, hfc⟩ := armCmpMem_sub816 (pb := .gpr (.reg rb)) (dst := dst) h816 hst₄
    exact ⟨hcc, ⟨hfc, fun hk => (congrArg (·.getXReg .X16) hr₄).trans (hs2_16 hk)⟩, hdm₄, hfr₄⟩
  · have hb : ¬ (n == 8 || n == 16) = true := by rcases h3264 with rfl | rfl <;> decide
    rw [ite_eq_right hb]
    have hpost : ∀ (s₃ : MachineData), s₃.regs = s₂.regs →
        s₃.status = StatusFlags.subs (va - vb) va vb → s₃.dmem = s.dmem →
        armMach.Frame armCondReads s s₃ armScratch [] maskNZCV →
        (armCmpCond o).interp s₃.status = o.evalBits va vb ∧
        ((∀ {lf}, armCmpMemFlagsOut o n (.gpr (.reg rb)) dst = some lf →
          FlagCmpOk armMach armGpr s₃ (if lf then va else vb) (if lf then vb else va) false) ∧
          (keep16 = true → s₃.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
        s₃.dmem = s.dmem ∧ armMach.Frame armCondReads s s₃ armScratch [] maskNZCV :=
      fun _ hrg hst₃ hdm₃ hfr₃ =>
        let ⟨hcc, hfc⟩ := armCmpMem_sub3264 (o := o) h3264 hst₃
        ⟨hcc, ⟨fun hfl => by obtain rfl := armCmpMemFlagsOut_eq_true hfl; exact hfc,
          fun hk => (congrArg (·.getXReg .X16) hrg).trans (hs2_16 hk)⟩, hdm₃, hfr₃⟩
    rcases h3264 with rfl | rfl
    · exact armWp_mono (armSubsReg_wp .W32 (h17b (.inl rfl)) hrb' hdmem₂ hfr₂)
        fun _ ⟨hrg, hst, hdm, hfr⟩ => hpost _ hrg hst hdm hfr
    · exact armWp_mono (armSubsReg_wp .W64 (h17b (.inr rfl)) hrb' hdmem₂ hfr₂)
        fun _ ⟨hrg, hst, hdm, hfr⟩ => hpost _ hrg hst hdm hfr

private theorem armCmpMemTail_wp [Host] {o : CmpOp} {n : Nat} {setup : List Instr}
    {addr : AddrExpr} {effAddr : BitVec 64} {pb : PArg Reg Empty ArmCond (.bits n)}
    {dst : PDst Reg Empty ArmCond .bool} {ci : List Instr} {clob : FlagMask}
    {va vb : BitVec n} {s : MachineData} {keep16 : Bool}
    (hn : n ∈ [8, 16, 32, 64])
    (hnoSp : ∃ rx, addr.base = .low (.reg rx) .W64)
    (hwpSetup : _root_.Program.wp (emitClean setup) (fun s' =>
      (∀ [Kraken.Labels] p, addr.eval s' p = (effAddr, s')) ∧
      (∀ x, x ≠ .X16 → s'.regs.getXReg x = s.regs.getXReg x) ∧
      s'.regs.SP = s.regs.SP ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' [.reg .X16] [] maskNone ∧
      (keep16 = true → s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s)
    (hk16 : keep16 = true →
      (∀ r ∈ dst.gprs, r ∉ armScratch) ∧ armCmpMemKeepX16 o n pb dst = true)
    (hc : armCmpMemTailIns o n setup addr pb dst = some (ci, clob))
    (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hload : loadVal (armMach.mem s) (.bits n) effAddr = some va)
    (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      armMach.PDstHolds s' .bool dst (o.evalBits va vb) ∧
      (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits va vb)) ∧
      (∀ {lf}, armCmpMemFlagsOut o n pb dst = some lf →
        FlagCmpOk armMach armGpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (dst.gprs ++ armScratch) [] clob ∧
      (keep16 = true → s'.regs.getXReg .X16 = s.regs.getXReg .X16))
      (fun _ _ => False) s := by
  have hn_mem := mem_armWidths hn
  have hrw_cases : (n = 8 ∨ n = 16) ∨ (n = 32 ∨ n = 64) :=
    hn_mem.elim (fun h => .inl (.inl h)) fun h =>
      h.elim (fun h => .inl (.inr h)) fun h => .inr h
  have hif_bind : ∀ {α β} (b : Bool) (x y : Option α) (f : α → Option β),
      (if b = true then x.bind f else y.bind f) = (if b = true then x else y).bind f := by
    intro α β b x y f; cases b <;> rfl
  dsimp only [armCmpMemTailIns] at hc; simp only [bind] at hc; rw [hif_bind] at hc
  rcases Option.bind_eq_some_iff.mp hc with ⟨ldDir, hldDir, hc'⟩
  have hld_wp := armCmpMemTail_load_wp hn_mem hnoSp hwpSetup hldDir hload
  have hev_fn : ∀ (sx sy : MachineData),
      ((∀ {lf}, armCmpMemFlagsOut o n pb dst = some lf →
        FlagCmpOk armMach armGpr sx (if lf then va else vb) (if lf then vb else va) false) ∧
        (keep16 = true → sx.regs.getXReg .X16 = s.regs.getXReg .X16)) →
      sy.status = sx.status →
      ((∀ r ∈ dst.gprs, r ∉ armScratch) → sy.regs.getXReg .X16 = sx.regs.getXReg .X16) →
      (∀ {lf}, armCmpMemFlagsOut o n pb dst = some lf →
        FlagCmpOk armMach armGpr sy (if lf then va else vb) (if lf then vb else va) false) ∧
        (keep16 = true → sy.regs.getXReg .X16 = s.regs.getXReg .X16) :=
    fun sx sy ⟨hfc, h16⟩ hsy hreg16 =>
      ⟨fun hfl co' cnd' hm hco => by simpa [Machine.evalCond, hsy] using hfc hfl co' cnd' hm hco,
       fun hk => (hreg16 (hk16 hk).1).trans (h16 hk)⟩
  have finish : ∀ {cond cmpSeq}, armCmpSeqFinish (setup ++ [ldDir] ++ cmpSeq) cond dst =
        some (ci, clob) →
      (∀ s₂, (n = 8 ∨ n = 16 → (s₂.regs.getXReg .X17).toBitVec.setWidth 32 =
          if armIsSignedCmp o then va.signExtend 32 else va.setWidth 32) →
        (n = 32 ∨ n = 64 → (s₂.regs.getXReg .X17).toBitVec.setWidth n = va) →
        (∀ x, x ≠ .X16 → x ≠ .X17 → s₂.regs.getXReg x = s.regs.getXReg x) →
        s₂.dmem = s.dmem → armMach.Frame armCondReads s s₂ armScratch [] maskNone →
        (keep16 = true → s₂.regs.getXReg .X16 = s.regs.getXReg .X16) →
        _root_.Program.wp (emitClean cmpSeq) (fun sx =>
          cond.interp sx.status = o.evalBits va vb ∧
          ((∀ {lf}, armCmpMemFlagsOut o n pb dst = some lf →
            FlagCmpOk armMach armGpr sx (if lf then va else vb) (if lf then vb else va) false) ∧
            (keep16 = true → sx.regs.getXReg .X16 = s.regs.getXReg .X16)) ∧
          sx.dmem = s.dmem ∧ armMach.Frame armCondReads s sx armScratch [] maskNZCV)
          (fun _ _ => False) s₂) →
      _root_.Program.wp (emitClean ci) (fun s' =>
        armMach.PDstHolds s' .bool dst (o.evalBits va vb) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits va vb)) ∧
        (∀ {lf}, armCmpMemFlagsOut o n pb dst = some lf →
          FlagCmpOk armMach armGpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (dst.gprs ++ armScratch) [] clob ∧
        (keep16 = true → s'.regs.getXReg .X16 = s.regs.getXReg .X16))
        (fun _ _ => False) s := fun hfin hstep =>
    armWp_mono (armCmpSeqFinish_wp (res := o.evalBits va vb)
      (fk := fun sx => (∀ {lf}, armCmpMemFlagsOut o n pb dst = some lf →
        FlagCmpOk armMach armGpr sx (if lf then va else vb) (if lf then vb else va) false) ∧
        (keep16 = true → sx.regs.getXReg .X16 = s.regs.getXReg .X16))
      (by rw [emitClean_append]; exact armWp_append hld_wp fun s₂ ⟨h1, h2, h3, h4, h5, h6⟩ =>
        hstep s₂ h1 h2 h3 h4 h5 h6)
      hev_fn hfin) fun _ ⟨hpd, hab, ⟨hfc, h16⟩, hdm, hfr⟩ => ⟨hpd, hab, hfc, hdm, hfr, h16⟩
  by_cases hsw : armCmpMemSwapped o dst = true
  · rw [ite_eq_left hsw] at hc'
    rcases Option.bind_eq_some_iff.mp hc' with ⟨sq, hsq, hfin⟩
    refine finish hfin fun s₂ h17a h17b hkeep hdmem₂ hfr₂ hs2_16 =>
      armWp_mono (armCmpMemSwapSeq_wp (va := va) hsq hrw_cases hgb hpb h17a h17b hkeep hdmem₂ hfr₂)
        fun sx ⟨hcc, hdm, hfr, hsx16⟩ =>
          ⟨hcc, ⟨fun hfl => (by rw [armCmpMemFlagsOut_swapped hsw] at hfl; cases hfl),
            fun hk => by
              have hkx : armCmpMemKeepX16 o n pb dst = true := (hk16 hk).2
              delta armCmpMemKeepX16 at hkx; rw [ite_eq_left hsw] at hkx
              cases pb with
              | vec vr => exact vr.elim
              | imm _ => cases hkx
              | gpr r => cases r with
                | SP => cases hkx
                | reg rb =>
                  have hn3264 : n = 32 ∨ n = 64 := by simpa [Bool.or_eq_true, beq_iff_eq] using hkx
                  exact (hsx16 ⟨rb, rfl⟩ hn3264).trans (hs2_16 hk)⟩, hdm, hfr⟩
  · rw [ite_eq_right hsw] at hc'
    cases pb with
    | vec vr => exact vr.elim
    | gpr r2 => cases r2 with
      | SP => cases hc'
      | reg rb =>
        dsimp only at hc'
        have hfin : armCmpSeqFinish (setup ++ [ldDir] ++ (if n == 8 || n == 16 then
            [armExtCmpInstrI .W32 .X17 rb (armExtOfNarrow (armIsSignedCmp o) n) .E0]
            else [armIselInsI (.SUBS_s (xzr (armWidthOf n)) (zr .X17 (armWidthOf n)) (sh rb))]))
            (armCmpCond o) dst = some (ci, clob) := by
          by_cases hb : (n == 8 || n == 16) = true
          · rw [ite_eq_left hb] at hc' ⊢; exact hc'
          · rw [ite_eq_right hb] at hc' ⊢; exact hc'
        have hne : rb ≠ .X16 ∧ rb ≠ .X17 := by
          simpa using ne_of_not_mem_armScratch (hgb (.reg rb) List.mem_cons_self)
        exact finish hfin fun s₂ h17a h17b hkeep hdmem₂ hfr₂ hs2_16 =>
          armCmpMemTail_reg_wp hrw_cases h17a h17b
            (by rw [hkeep rb hne.1 hne.2]; simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2)
            hdmem₂ hfr₂ hs2_16
    | imm cb =>
      dsimp only at hc'
      obtain rfl : vb = cb := hpb.symm
      rcases Option.bind_eq_some_iff.mp (show Option.bind (if n == 8 || n == 16 then
          let c32 := if armIsSignedCmp o then vb.signExtend 32 else vb.setWidth 32
          match armCmpImmIns? .W32 .X17 c32 with
          | some cmp => some cmp
          | none => some (armMovImmI .X16 (c32.setWidth 64) ++
              [armIselInsI (.SUBS_s (xzr .W32) (zr .X17 .W32) (sh .X16))])
          else
          match armCmpImmIns? (armWidthOf n) .X17 vb with
          | some cmp => some cmp
          | none => some (armMovImmI .X16 (vb.setWidth 64) ++
              [armIselInsI (.SUBS_s (xzr (armWidthOf n)) (zr .X17 (armWidthOf n)) (sh .X16))]))
          (fun cmpSeq => armCmpSeqFinish (setup ++ [ldDir] ++ cmpSeq) (armCmpCond o) dst) =
          some (ci, clob) from by
          by_cases hb : (n == 8 || n == 16) = true
          · rw [ite_eq_left hb] at hc' ⊢; dsimp only at hc' ⊢
            cases hci : armCmpImmIns? .W32 .X17
                (if armIsSignedCmp o then vb.signExtend 32 else vb.setWidth 32) <;>
              (simp only [hci] at hc' ⊢; exact hc')
          · rw [ite_eq_right hb] at hc' ⊢
            cases hci : armCmpImmIns? (armWidthOf n) .X17 vb <;>
              (simp only [hci] at hc' ⊢; exact hc')) with ⟨cmpSeq, hcmpSeq, hfin⟩
      exact finish hfin fun s₂ h17a h17b _ hdmem₂ hfr₂ hs2_16 =>
        armCmpMemTail_imm_wp hrw_cases hk16 hsw hcmpSeq h17a h17b hdmem₂ hfr₂ hs2_16

private theorem armCmpMem_core_wp [Host] {o : CmpOp} {n : Nat} {a : AddrArg Reg}
    {pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool}
    {ci : List Instr} {clob : FlagMask} {va vb : BitVec n} {s : MachineData}
    (hc : armCmpMemIns o n a pb dst = some (ci, clob))
    (hargs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ armScratch)
    (hload : loadVal (armMach.mem s) (.bits n) (a.eval (armMach.getGpr s)) = some va)
    (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      armMach.PDstHolds s' .bool dst (o.evalBits va vb) ∧
      (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits va vb)) ∧
      (∀ {lf}, armCmpMemFlagsOut o n pb dst = some lf →
        FlagCmpOk armMach armGpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (dst.gprs ++ armScratch) [] clob)
      (fun _ _ => False) s := by
  have haregs : ∀ r ∈ a.regs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_left _ hr)
  have hgb : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr => hargs r (List.mem_append_right _ hr)
  dsimp only [armCmpMemIns] at hc
  obtain ⟨⟨ci', cl', _, _⟩, hci, hEq⟩ := Option.map_eq_some_iff.mp hc
  dsimp only at hEq
  obtain ⟨rfl, rfl⟩ : ci' = ci ∧ cl' = clob := by simpa only [Prod.mk.injEq] using hEq
  dsimp only [armCmpMemAddrScrIns] at hci
  split at hci
  · simp at hci
  · rename_i hn
    replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn_sc : ∃ scale, armMemScale (.bits n) = some scale := by
      rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    rcases hn_sc with ⟨scale, hscale⟩
    simp only [bind, Option.bind_some, hscale] at hci
    obtain ⟨hva, hci⟩ := of_ite_not_none hci
    have hsetup := armSetupAddrScr2_wp [] none scale a s haregs hva (scrOk_nil s) trivial
    generalize armSetupAddrScr2 [] none scale a = res at hci hsetup
    rcases res with ⟨setup, addr, scr1, sa1⟩
    rcases hsetup with ⟨hnoSp, hwpSetup⟩
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hci
    rcases hci with ⟨⟨ci0, cl⟩, htail, rfl, rfl, _, _⟩
    refine armWp_mono (armCmpMemTail_wp (keep16 := false) hn hnoSp
      (armWp_mono hwpSetup fun _ ⟨h1, h2, h3, h4, h5, h6, _, _⟩ =>
        ⟨h1, h2, h3, h4, h5, h6, fun h => by cases h⟩)
      (fun h => by cases h) htail hgb hload hpb) ?_
    rintro _ ⟨h1, h2, h3, h4, h5, _⟩; exact ⟨h1, h2, h3, h4, h5⟩

private theorem armCmpMemZextIdx_core_wp [Host] {o : CmpOp} {n : Nat} {base idx : Reg}
    {sc : AddrScale}
    {disp : Int64} {pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool}
    {ci : List Instr} {clob : FlagMask} {va : BitVec n} {vb : BitVec 64} {vi : BitVec 32}
    {vb_arg : BitVec n} {s : MachineData}
    (hc : armCmpMemZextIdxIns o n base idx sc disp pb dst = some (ci, clob))
    (hbase : base ∉ armScratch) (hidx : idx ∉ armScratch)
    (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hvb : GprHolds (armMach.getGpr s base) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s idx) (.bits 32) vi)
    (hload : loadVal (armMach.mem s) (.bits n)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : armMach.PArgHolds s (.bits n) pb vb_arg) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      armMach.PDstHolds s' .bool dst (o.evalBits va vb_arg) ∧
      (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits va vb_arg)) ∧
      (∀ {lf}, armCmpMemFlagsOut o n pb dst = some lf →
        FlagCmpOk armMach armGpr s' (if lf then va else vb_arg) (if lf then vb_arg else va)
          false) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (dst.gprs ++ armScratch) [] clob)
      (fun _ _ => False) s := by
  dsimp only [armCmpMemZextIdxIns] at hc
  obtain ⟨⟨ci', cl', _, _⟩, hci, hEq⟩ := Option.map_eq_some_iff.mp hc
  dsimp only at hEq
  obtain ⟨rfl, rfl⟩ : ci' = ci ∧ cl' = clob := by simpa only [Prod.mk.injEq] using hEq
  dsimp only [armCmpMemZextIdxAddrScrIns] at hci
  split at hci
  · simp at hci
  · rename_i hn
    replace hn := not_not_eq_true hn
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn_sc : ∃ scale, armMemScale (.bits n) = some scale := by
      rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    rcases hn_sc with ⟨scale, hscale⟩
    simp only [bind, Option.bind_some, hscale] at hci
    rcases Option.bind_eq_some_iff.mp hci with ⟨⟨setup, addr, scr1, sa1⟩, hsa, hci'⟩
    dsimp only at hci'
    rcases Option.bind_eq_some_iff.mp hci' with ⟨⟨ci0, cl⟩, htail, hEq2⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hEq2
    rcases hEq2 with ⟨rfl, rfl, _, _⟩
    rcases base with rbx | _ <;> rcases idx with rix | _ <;>
      (try dsimp only [armSetupAddrZextScr2] at hsa) <;> try simp at hsa
    rcases hsa with ⟨hva, hsa⟩
    have hsetup := armSetupIdxDispAddrScr_wp [] none true scale rbx rix sc disp s
      (xreg_ne_scratch_of_not_mem hidx).1 hva (scrOk_nil s) trivial
    rw [hsa] at hsetup
    have hrb_eq : (s.regs.getXReg rbx).toBitVec = vb := by
      simpa [GprHolds, armMach, get_reg] using hvb.2
    have hri_eq : (s.regs.getXReg rix).toBitVec.setWidth 32 = vi := by
      simpa [GprHolds, armMach, get_reg] using hvi.2
    rw [hrb_eq, hri_eq] at hsetup
    rcases hsetup with ⟨hnoSp, hwpSetup⟩
    refine armWp_mono (armCmpMemTail_wp (keep16 := false) hn hnoSp
      (armWp_mono hwpSetup fun _ ⟨h1, h2, h3, h4, h5, h6, _, _⟩ =>
        ⟨h1, h2, h3, h4, h5, h6, fun h => by cases h⟩)
      (fun h => by cases h) htail hgb hload hpb) ?_
    rintro _ ⟨h1, h2, h3, h4, h5, _⟩; exact ⟨h1, h2, h3, h4, h5⟩

/-- `FallsTo` specification matching `GprTarget.cmpMem_spec` for `armCmpMem`. -/
theorem armCmpMem_spec {h : Host} {k : Nat} {co : CmpOp} {w : Nat} {a : AddrArg Reg}
    {pb : PArg Reg Empty ArmCond (.bits w)} {pd : PDst Reg Empty ArmCond .bool}
    {c : List Directive} {clob : FlagMask} {va vb : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armCmpMem co w a pb pd = some (c, clob))
    (hargs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ armScratch)
    (_hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hload : loadVal (armMach.mem s) (.bits w) (a.eval (armMach.getGpr s)) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb) :
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  exact armFallsTo_of_wp (armWp_mono (armCmpMem_core_wp hc hargs hload hpb)
    fun _ ⟨hpd, _, _, hdm, hfr⟩ => ⟨⟨hpd, hdm⟩, hfr⟩)

/-- Flag-reuse `FallsTo` specification matching `GprTarget.cmpMem_flags_spec` for `armCmpMem`. -/
theorem armCmpMem_flags_spec {h : Host} {k : Nat} {co : CmpOp} {w : Nat} {a : AddrArg Reg}
    {pb : PArg Reg Empty ArmCond (.bits w)} {pd : PDst Reg Empty ArmCond .bool}
    {lhsFirst : Bool} {c : List Directive} {clob : FlagMask} {va vb : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hfl : armCmpMemFlagsOut co w pb pd = some lhsFirst)
    (hc_in : armCmpMem co w a pb pd = some (c, clob))
    (hargs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ armScratch)
    (_hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hload : loadVal (armMach.mem s) (.bits w) (a.eval (armMach.getGpr s)) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb) :
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        FlagCmpOk armMach armGpr s' (if lhsFirst then va else vb)
          (if lhsFirst then vb else va) false ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  exact armFallsTo_of_wp (armWp_mono (armCmpMem_core_wp hc hargs hload hpb)
    fun _ ⟨hpd, _, hfc, hdm, hfr⟩ => ⟨⟨hpd, hfc hfl, hdm⟩, hfr⟩)

/-- `FallsTo` specification matching `GprTargetExt.cmpMemZextIdx_spec` for `armCmpMemZextIdx`. -/
theorem armCmpMemZextIdx_spec {h : Host} {k : Nat} {co : CmpOp} {w : Nat} {rb ri : Reg}
    {sc : AddrScale} {disp : Int64} {pb : PArg Reg Empty ArmCond (.bits w)}
    {pd : PDst Reg Empty ArmCond .bool} {c : List Directive} {clob : FlagMask}
    {va : BitVec w} {vb : BitVec 64} {vi : BitVec 32} {vb_arg : BitVec w}
    {s : MachineData} {post : MachineState → Prop}
    (hc_in : armCmpMemZextIdx co w rb ri sc disp pb pd = some (c, clob))
    (hrb : rb ∉ armScratch) (hri : ri ∉ armScratch)
    (hargs : ∀ r ∈ pb.gprs, r ∉ armScratch) (_hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hvb : GprHolds (armMach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s ri) (.bits 32) vi)
    (hload : loadVal (armMach.mem s) (.bits w)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb_arg) :
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (co.evalBits va vb_arg) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  exact armFallsTo_of_wp (armWp_mono
    (armCmpMemZextIdx_core_wp hc hrb hri hargs hvb hvi hload hpb)
    fun _ ⟨hpd, _, _, hdm, hfr⟩ => ⟨⟨hpd, hdm⟩, hfr⟩)

/-- Flag-reuse `FallsTo` specification for `armCmpMemZextIdx`. -/
theorem armCmpMemZextIdx_flags_spec {h : Host} {k : Nat} {co : CmpOp} {w : Nat} {rb ri : Reg}
    {sc : AddrScale} {disp : Int64} {pb : PArg Reg Empty ArmCond (.bits w)}
    {pd : PDst Reg Empty ArmCond .bool} {lhsFirst : Bool} {c : List Directive} {clob : FlagMask}
    {va : BitVec w} {vb : BitVec 64} {vi : BitVec 32} {vb_arg : BitVec w}
    {s : MachineData} {post : MachineState → Prop}
    (hfl : armCmpMemFlagsOut co w pb pd = some lhsFirst)
    (hc_in : armCmpMemZextIdx co w rb ri sc disp pb pd = some (c, clob))
    (hrb : rb ∉ armScratch) (hri : ri ∉ armScratch)
    (hargs : ∀ r ∈ pb.gprs, r ∉ armScratch) (_hd : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (hvb : GprHolds (armMach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s ri) (.bits 32) vi)
    (hload : loadVal (armMach.mem s) (.bits w)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb_arg) :
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (co.evalBits va vb_arg) ∧
        FlagCmpOk armMach armGpr s' (if lhsFirst then va else vb_arg)
          (if lhsFirst then vb_arg else va) false ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  exact armFallsTo_of_wp (armWp_mono
    (armCmpMemZextIdx_core_wp hc hrb hri hargs hvb hvi hload hpb)
    fun _ ⟨hpd, _, hfc, hdm, hfr⟩ => ⟨⟨hpd, hfc hfl, hdm⟩, hfr⟩)

/-- Canonical `.bool` zero-ext `FallsTo` specification for `armCmpMemZextIdx`. -/
theorem armCmpMemZextIdx_zext {h : Host} {k : Nat} {co : CmpOp} {w : Nat} {rb ri : Reg}
    {sc : AddrScale} {disp : Int64} {pb : PArg Reg Empty ArmCond (.bits w)} {rd : Reg}
    {c : List Directive} {clob : FlagMask}
    {va : BitVec w} {vb : BitVec 64} {vi : BitVec 32} {vb_arg : BitVec w}
    {s : MachineData} {post : MachineState → Prop}
    (hc_in : armCmpMemZextIdx co w rb ri sc disp pb (.gpr rd) = some (c, clob))
    (hrb : rb ∉ armScratch) (hri : ri ∉ armScratch)
    (hargs : ∀ r ∈ pb.gprs, r ∉ armScratch) (_hrd : rd ∉ armScratch)
    (hvb : GprHolds (armMach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (armMach.getGpr s ri) (.bits 32) vi)
    (hload : loadVal (armMach.mem s) (.bits w)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb_arg) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) .bool (co.evalBits va vb_arg) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  exact armFallsTo_of_wp (armWp_mono
    (armCmpMemZextIdx_core_wp hc hrb hri hargs hvb hvi hload hpb)
    fun _ ⟨_, hab, _, hdm, hfr⟩ => ⟨⟨hab rd rfl, hdm⟩, by simpa using hfr⟩)

private theorem armAluShift_eval {w : Nat} (sh : AluShift) (v : BitVec w) (k : Nat) :
    (armAluShift sh).eval v k = sh.eval v k := by
  cases sh <;> rfl

/-- `GprTarget.shiftAlu_spec` for `armShiftAlu` (via `armShiftedAlu_spec`). -/
theorem armShiftAlu_spec {h : Host} {k w : Nat} {code : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : AluShift} {n : Nat} {rd : Reg} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec w} {s : MachineData} {post : MachineState → Prop}
    (hc : armGpr.shiftAlu w code ra rb sh n rd = some (c, clob))
    (_ : ra ∉ armScratch) (_ : rb ∉ armScratch) (_ : rd ∉ armScratch)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => code.wp (va, sh.eval vb n, ()) (fun (res, ()) =>
        GprHolds (armMach.getGpr s' rd) (.bits w) res) ∧ armMach.mem s' = armMach.mem s) post :=
  (armShiftedAlu_spec h code ra rb (armAluShift sh) n rd c clob hc s va vb ha hb post).conseq
    fun _ ⟨hw, hm, _⟩ _ => ⟨by rw [armAluShift_eval] at hw; exact hw, hm⟩

/-- `GprTarget.shiftAlu_zero32` for `armShiftAlu` (via `armShiftedAlu_zero32`). -/
theorem armShiftAlu_zero32 {h : Host} {k : Nat} {code : OpCode [.bits 32, .bits 32] [.bits 32]}
    {ra rb : Reg} {sh : AluShift} {n : Nat} {rd : Reg} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec 32} {s : MachineData} {post : MachineState → Prop}
    (hc : armGpr.shiftAlu 32 code ra rb sh n rd = some (c, clob))
    (_ : ra ∉ armScratch) (_ : rb ∉ armScratch) (_ : rd ∉ armScratch)
    (ha : GprHolds (armMach.getGpr s ra) (.bits 32) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits 32) vb) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => code.wp (va, sh.eval vb n, ()) (fun (res, ()) =>
        armMach.getGpr s' rd = res.setWidth 64) ∧ armMach.mem s' = armMach.mem s) post :=
  (armShiftedAlu_zero32 h code ra rb (armAluShift sh) n rd c clob hc s va vb ha hb post).conseq
    fun _ ⟨hw, hm, _⟩ _ => ⟨by rw [armAluShift_eval] at hw; exact hw, hm⟩

/-- `GprTarget.shiftCmp_spec` for `armShiftCmp` (via `armShiftedCmp_spec`). -/
theorem armShiftCmp_spec {h : Host} {k : Nat} {o : CmpOp} {w : Nat} {ra rb : Reg}
    {sh : AluShift} {n : Nat} {lhsShift : Bool} {pd : PDst Reg Empty ArmCond .bool}
    {c : List Directive} {clob : FlagMask} {va vb : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hc : armGpr.shiftCmp o w ra rb sh n lhsShift pd = some (c, clob))
    (_ : ra ∉ armScratch) (_ : rb ∉ armScratch) (_ : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (o.evalBits lhs rhs) ∧
        armMach.mem s' = armMach.mem s) post :=
  (armShiftedCmp_spec h ra rb (armAluShift sh) n lhsShift pd c clob hc s va vb ha hb post).conseq
    fun _ ⟨hpd, _, hdm⟩ _ => by simp only [armAluShift_eval] at hpd; exact ⟨hpd, hdm⟩

/-- `GprTarget.shiftCmp_flags_spec` for `armShiftCmp` (via `armShiftedCmp_spec`). -/
theorem armShiftCmp_flags_spec {h : Host} {k : Nat} {o : CmpOp} {w : Nat} {ra rb : Reg}
    {sh : AluShift} {n : Nat} {lhsShift : Bool} {pd : PDst Reg Empty ArmCond .bool} {lf : Bool}
    {c : List Directive} {clob : FlagMask} {va vb : BitVec w} {s : MachineData}
    {post : MachineState → Prop}
    (hfl : armGpr.shiftCmpFlagsOut? o w lhsShift pd = some lf)
    (hc : armGpr.shiftCmp o w ra rb sh n lhsShift pd = some (c, clob))
    (_ : ra ∉ armScratch) (_ : rb ∉ armScratch) (_ : ∀ r ∈ pd.gprs, r ∉ armScratch)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    armMach.FallsTo armCondReads h k c (pd.gprs ++ armScratch) [] clob s
      (fun s' => armMach.PDstHolds s' .bool pd (o.evalBits lhs rhs) ∧
        FlagCmpOk armMach armGpr s' (if lf then lhs else rhs) (if lf then rhs else lhs) false ∧
        armMach.mem s' = armMach.mem s) post :=
  (armShiftedCmp_spec h ra rb (armAluShift sh) n lhsShift pd c clob hc s va vb ha hb post).conseq
    fun _ ⟨hpd, hfc, hdm⟩ _ => by
      simp only [armAluShift_eval] at hpd hfc
      exact ⟨hpd, hfc hfl, hdm⟩

section ParserChecks

open Kraken.AArch64.Parser

private example :
    ⸨prog|
      subs wzr, w1, #112
      subs wzr, w2, w3
      cbz w4, L_tgt
      cbnz w5, L_tgt
      ldrsb x17, [x1]
      subs wzr, w17, #0
      csinc x0, xzr, xzr, le
      ldrb w17, [x1, #4]
      subs wzr, w17, #42
      ldrsh x17, [x1, x2, lsl #1]
      subs wzr, w17, w3, sxth #0
    ⸩ =
      (armCmpZextOp .eq 8 true false (.gpr (.reg .X1)) (.imm 112#8)
        (.flag .eq)).elim [] Prod.fst ++
      (armCmpZextOp .ult 8 true true (.gpr (.reg .X2)) (.gpr (.reg .X3))
        (.flag .cc)).elim [] Prod.fst ++
      (armCmpZeroZextJcc true .eq 8 (.reg .X4) "L_tgt").elim [] Prod.fst ++
      (armCmpZeroZextJcc true .ne 16 (.reg .X5) "L_tgt").elim [] Prod.fst ++
      (armCmpMem .sgt 8 (.baseDisp (.reg .X1) 0) (.imm 0#8)
        (.gpr (.reg .X0))).elim [] Prod.fst ++
      (armCmpMem .eq 8 (.baseDisp (.reg .X1) 4) (.imm 42#8)
        (.flag .eq)).elim [] Prod.fst ++
      (armCmpMem .slt 16 (.baseIdxDisp (.reg .X1) (.reg .X2) .s2 0) (.gpr (.reg .X3))
        (.flag .lt)).elim [] Prod.fst := by rfl

/-- Swapped-condition (`cc = armCmpCond o.swap`) reversed-operand `pb - mem` forms. -/
private example :
    ⸨prog|
      ldr x17, [x1]
      subs xzr, x3, x17
      ldrsb x17, [x1]
      movz x16, #5
      subs wzr, w16, w17
      ldrb w17, [x1, #4]
      ubfm w16, w3, #0, #7
      subs wzr, w16, w17
    ⸩ =
      (armCmpMem .ult 64 (.baseDisp (.reg .X1) 0) (.gpr (.reg .X3))
        (.flag .hi)).elim [] Prod.fst ++
      (armCmpMem .slt 8 (.baseDisp (.reg .X1) 0) (.imm 5#8)
        (.flag .gt)).elim [] Prod.fst ++
      (armCmpMem .ult 8 (.baseDisp (.reg .X1) 4) (.gpr (.reg .X3))
        (.flag .hi)).elim [] Prod.fst := by rfl

end ParserChecks


theorem armCmpMem_zext (_ : armGpr.zeroExtBoolCmp = true) {h : Host} {k : Nat}
    {co : CmpOp} {w : Nat} {a : AddrArg Reg} {pb : PArg Reg Empty ArmCond (.bits w)}
    {rd : Reg} {c : List Directive} {clob : FlagMask} {va vb : BitVec w}
    {s : MachineData} {post : MachineState → Prop}
    (hc_in : armGpr.cmpMem co w a pb (.gpr rd) = some (c, clob))
    (hargs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ armScratch) (_hrd : rd ∉ armScratch)
    (hload : loadVal (armMach.mem s) (.bits w) (a.eval (armMach.getGpr s)) = some va)
    (hpb : armMach.PArgHolds s (.bits w) pb vb) :
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) .bool (co.evalBits va vb) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  refine armFallsTo_of_wp (armWp_mono (armCmpMem_core_wp hc hargs hload hpb) ?_)
  rintro s' ⟨_, habi, _, hdm, hfr⟩
  exact ⟨⟨habi rd rfl, hdm⟩, by simpa using hfr⟩

theorem armShiftCmp_zext (_ : armGpr.zeroExtBoolCmp = true) {h : Host} {k : Nat}
    {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : AluShift} {n : Nat} {lhsShift : Bool}
    {rd : Reg} {c : List Directive} {clob : FlagMask} {va vb : BitVec w}
    {s : MachineData} {post : MachineState → Prop}
    (hc : armGpr.shiftCmp o w ra rb sh n lhsShift (.gpr rd) = some (c, clob))
    (_ : ra ∉ armScratch) (_ : rb ∉ armScratch) (_hrd : rd ∉ armScratch)
    (hpa : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hpb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShift then sh.eval va n else va
    let rhs := if lhsShift then vb else sh.eval vb n
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits lhs rhs) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  refine armFallsTo_of_wp (armWp_mono (armShiftedCmp_wp hc hpa hpb) ?_)
  rintro s' ⟨_, habi, _, hdm, hfr⟩
  have hsh : (armAluShift sh).eval = @sh.eval w := by funext v m; cases sh <;> rfl
  refine ⟨⟨?_, hdm⟩, by simpa using hfr⟩
  cases lhsShift <;> simpa [hsh] using habi rd rfl


theorem armCmpMemAddrScr_noLab {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {co : CmpOp} {w : Nat} {a : AddrArg Reg} {pb : PArg Reg Empty ArmCond (.bits w)}
    {pd : PDst Reg Empty ArmCond .bool} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} {saOut : Option (ScrAddr Reg)}
    (hc : armCmpMemAddrScr scr sa co w a pb pd = some (c, clob, scrOut, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by
  dsimp only [armCmpMemAddrScr] at hc
  obtain ⟨⟨ci, _, _, _⟩, _, h⟩ := Option.map_eq_some_iff.mp hc
  have h1 := (Prod.mk.inj h).1
  dsimp only at h1; rw [← h1]
  exact emitClean_noLab ci l

theorem armCmpMemZextIdxAddrScr_noLab {scr : List (Reg × BitVec 64)} {sa : Option (ScrAddr Reg)}
    {co : CmpOp} {w : Nat} {rb ri : Reg} {sc : AddrScale} {disp : Int64}
    {pb : PArg Reg Empty ArmCond (.bits w)} {pd : PDst Reg Empty ArmCond .bool}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {saOut : Option (ScrAddr Reg)}
    (hc : armCmpMemZextIdxAddrScr scr sa co w rb ri sc disp pb pd =
      some (c, clob, scrOut, saOut)) (l : Sym) : Kraken.Directive.label l ∉ c := by
  dsimp only [armCmpMemZextIdxAddrScr] at hc
  obtain ⟨⟨ci, _, _, _⟩, _, h⟩ := Option.map_eq_some_iff.mp hc
  have h1 := (Prod.mk.inj h).1
  dsimp only at h1; rw [← h1]
  exact emitClean_noLab ci l


private theorem armCmpSeqFinish_prepend {setup cmpCode : List Instr} {cond : ArmCond}
    {dst : PDst Reg Empty ArmCond .bool} {ci : List Instr} {clob : FlagMask}
    (h : armCmpSeqFinish (setup ++ cmpCode) cond dst = some (ci, clob)) :
    ∃ ci0, armCmpSeqFinish cmpCode cond dst = some (ci0, clob) ∧ ci = setup ++ ci0 := by
  cases dst with
  | vec v => exact v.elim
  | flag c =>
    delta armCmpSeqFinish at h; dsimp only at h
    by_cases hcc : (c == cond) = true
    · simp only [hcc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨cmpCode, by delta armCmpSeqFinish; dsimp only; rw [ite_eq_left hcc], rfl⟩
    · simp [hcc] at h
  | gpr r => cases r with
    | SP => delta armCmpSeqFinish at h; cases h
    | reg d =>
      delta armCmpSeqFinish at h; dsimp only at h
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
  have wrap : ∀ {f : Instr → Option (List Instr × FlagMask)},
      (∃ ci0, f ldDir = some (ci0, clob) ∧ ci = setup ++ ci0) →
      ∃ ci0, (if ((n == 8 || n == 16) && armIsSignedCmp o) = true then armLoadSextDirI n .X17 addr
        else armLoadDirI (.bits n) .X17 addr).bind f = some (ci0, clob) ∧ ci = setup ++ ci0 :=
    fun ⟨ci0, h0, heq⟩ => ⟨ci0, Option.bind_eq_some_iff.mpr ⟨ldDir, hldDir, h0⟩, heq⟩
  have bind_pre : ∀ {cond} {m : Option (List Instr)},
      (m.bind fun cmpSeq => armCmpSeqFinish (setup ++ [ldDir] ++ cmpSeq) cond dst) =
        some (ci, clob) →
      ∃ ci0, (m.bind fun cmpSeq =>
        armCmpSeqFinish ([] ++ [ldDir] ++ cmpSeq) cond dst) = some (ci0, clob) ∧
        ci = setup ++ ci0 := by
    intro cond m hm
    rcases Option.bind_eq_some_iff.mp hm with ⟨cmpSeq, hcmp, hfin⟩
    rw [List.append_assoc] at hfin
    obtain ⟨ci0, hfin0, rfl⟩ := armCmpSeqFinish_prepend hfin
    exact ⟨ci0, Option.bind_eq_some_iff.mpr ⟨cmpSeq, hcmp, hfin0⟩, rfl⟩
  refine wrap ?_
  by_cases hsw : armCmpMemSwapped o dst = true
  · rw [ite_eq_left hsw] at hc' ⊢; exact bind_pre hc'
  · rw [ite_eq_right hsw] at hc' ⊢
    cases pb with
    | vec v => exact v.elim
    | gpr r => cases r with
      | SP => cases hc'
      | reg _ =>
        dsimp only at hc' ⊢
        by_cases hw8 : (n == 8 || n == 16) = true
        · rw [ite_eq_left hw8] at hc' ⊢; exact bind_pre hc'
        · rw [ite_eq_right hw8] at hc' ⊢; exact bind_pre hc'
    | imm _ =>
      dsimp only at hc' ⊢
      by_cases hw8 : (n == 8 || n == 16) = true
      · rw [ite_eq_left hw8] at hc' ⊢
        cases himm : armCmpImmIns? .W32 .X17
            (if armIsSignedCmp o = true then _ else _) <;>
          (simp only [himm] at hc' ⊢; exact bind_pre hc')
      · rw [ite_eq_right hw8] at hc' ⊢
        cases himm : armCmpImmIns? (armWidthOf n) .X17 _ <;>
          (simp only [himm] at hc' ⊢; exact bind_pre hc')

private theorem armCmpMemFlagsOut_of_noWidth {o : CmpOp} {w : Nat}
    {pb : PArg Reg Empty ArmCond (.bits w)} {pd : PDst Reg Empty ArmCond .bool} {lf : Bool}
    (hw : [8, 16, 32, 64].contains w = true) (hsp : pb ≠ .gpr .SP)
    (hfl : armGpr.cmpMemFlagsOut? o pd = some lf) : armCmpMemFlagsOut o w pb pd = some lf := by
  change armCmpMemFlagsOut? o pd = some lf at hfl
  delta armCmpMemFlagsOut? at hfl
  delta armCmpMemFlagsOut
  have hsgn : ¬(!armIsSignedCmp o) = true := fun hb => by
    rw [ite_eq_left hb] at hfl; cases hfl
  rw [ite_eq_right hsgn] at hfl
  have hsgnT : armIsSignedCmp o = true := not_not_eq_true hsgn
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
     by_cases hsw : armCmpMemSwapped o pd = true
     · rw [ite_eq_left hsw] at hc'
       rcases Option.bind_eq_some_iff.mp hc' with ⟨_, hsq, _⟩
       delta armCmpMemSwapSeq at hsq; cases hsq
     · rw [ite_eq_right hsw] at hc'; cases hc')

private theorem armCmpMemTail_addrScr_finish [Host] {o : CmpOp} {w : Nat}
    {setup : List Instr} {addr : AddrExpr} {effAddr : BitVec 64}
    {pb : PArg Reg Empty ArmCond (.bits w)} {pd : PDst Reg Empty ArmCond .bool}
    {ci0 : List Instr} {cl : FlagMask} {va vb : BitVec w}
    {scr1 : List (Reg × BitVec 64)} {sa1 : Option (ScrAddr Reg)} {s : MachineData}
    (hw : [8, 16, 32, 64].contains w = true)
    (hnoSp : ∃ rx, addr.base = .low (.reg rx) .W64)
    (hwpSetup : _root_.Program.wp (emitClean setup) (fun s₁ =>
      (∀ [Kraken.Labels] p, addr.eval s₁ p = (effAddr, s₁)) ∧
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
      (∀ [Kraken.Labels] p, addr.eval s' p = (effAddr, s')) ∧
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
        exact scrAddrOk_kill_reg (hd rd List.mem_cons_self) hsa₁
          (congrArg UInt64.toBitVec (h16' hk)) fun r hr hnr =>
          hfr'.1 r (by change r ∉ rd :: armScratch; simp [hr, hnr])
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
  delta armCmpMemAddrScr at hc_in
  obtain ⟨⟨ciAll, cl', scr', sa'⟩, hci, hEq⟩ := Option.map_eq_some_iff.mp hc_in
  dsimp only at hEq
  obtain ⟨h1, h2, h3, h4⟩ : emitClean ciAll = c ∧ cl' = clob ∧ scr' = scrOut ∧ sa' = saOut := by
    simpa only [Prod.mk.injEq] using hEq
  subst h1; subst h2; subst h3; subst h4
  clear hc_in; have hc_in := hci; clear hci
  dsimp only [armCmpMemAddrScrIns] at hc_in
  split at hc_in; · simp at hc_in
  rename_i hn'
  have hw : [8, 16, 32, 64].contains w = true := not_not_eq_true hn'
  cases hsc : armMemScale (.bits w) with
  | none => simp [hsc] at hc_in
  | some scale =>
    simp only [hsc, bind, Option.bind_some] at hc_in
    obtain ⟨hva, hc_in⟩ := of_ite_not_none hc_in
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
  delta armCmpMemZextIdxAddrScr at hc_in
  obtain ⟨⟨ciAll, cl', scr', sa'⟩, hci, hEq⟩ := Option.map_eq_some_iff.mp hc_in
  dsimp only at hEq
  obtain ⟨h1, h2, h3, h4⟩ : emitClean ciAll = c ∧ cl' = clob ∧ scr' = scrOut ∧ sa' = saOut := by
    simpa only [Prod.mk.injEq] using hEq
  subst h1; subst h2; subst h3; subst h4
  clear hc_in; have hc_in := hci; clear hci
  dsimp only [armCmpMemZextIdxAddrScrIns] at hc_in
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
    have hrb_eq : (s.regs.getXReg rbx).toBitVec = vb := by
      simpa [GprHolds, armMach, get_reg] using hvb.2
    have hri_eq : (s.regs.getXReg rix).toBitVec.setWidth 32 = vi := by
      simpa [GprHolds, armMach, get_reg] using hvi.2
    have hsetup := armSetupIdxDispAddrScr_wp scr sa true scale rbx rix sc disp s
      (xreg_ne_scratch_of_not_mem hri).1 hva hscr hsa
    rw [hsa2, hrb_eq, hri_eq] at hsetup
    rcases hsetup with ⟨hnoSp, hwpSetup⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hc2
    rcases hc2 with ⟨⟨ci, cl⟩, htail, rfl, rfl, rfl, rfl⟩
    obtain ⟨ci0, htail0, rfl⟩ := armCmpMemTail_prepend htail
    exact armFallsTo_of_wp (armCmpMemTail_addrScr_finish hw hnoSp
      (armWp_mono hwpSetup fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
        ⟨h1, h2, h3, h4, h5, h6, h7, h8 hrb hri⟩)
      htail0 hargs hd hload hpb)

/-! ## `PureB` Bounds for `armCmpMem*` -/

private theorem armCmpMemSwapSeq_pure {sgn n pb sq}
    (h : armCmpMemSwapSeq sgn n pb = some sq) : PureIns 5 sq := by
  cases pb with
  | vec v => exact v.elim
  | gpr r => cases r with
    | SP => delta armCmpMemSwapSeq at h; cases h
    | reg rb =>
      delta armCmpMemSwapSeq at h; dsimp only at h
      by_cases hb : (n == 8 || n == 16) = true
      · rw [ite_eq_left hb] at h; cases Option.some.inj h
        exact PureIns.mono (by decide) (PureIns.cons (by cases sgn <;> rfl) (PureIns.single rfl))
      · rw [ite_eq_right hb] at h; cases Option.some.inj h
        exact PureIns.mono (by decide) (PureIns.single rfl)
  | imm cb =>
    delta armCmpMemSwapSeq at h; dsimp only at h
    by_cases hb : (n == 8 || n == 16) = true
    · rw [ite_eq_left hb] at h; cases Option.some.inj h
      exact PureIns.append (armMovImmI_pure _ _) (PureIns.single rfl)
    · rw [ite_eq_right hb] at h; cases Option.some.inj h
      exact PureIns.append (armMovImmI_pure _ _) (PureIns.single rfl)

private theorem armCmpSeqFinish_pure {m : Nat} {pre : List Instr} {cond : ArmCond}
    {dst : PDst Reg Empty ArmCond Ty.bool} {ci : List Instr} {cl : FlagMask}
    (hm : armCmpSeqFinish pre cond dst = some (ci, cl))
    (hpre : PureIns m pre) : PureIns (m + 1) ci := by
  cases dst with
  | vec v => exact v.elim
  | gpr r => cases r with
    | SP => delta armCmpSeqFinish at hm; cases hm
    | reg d =>
      delta armCmpSeqFinish at hm; rcases Option.some.inj hm with ⟨rfl, _⟩
      exact PureIns.append hpre (PureIns.single rfl)
  | flag cf =>
    delta armCmpSeqFinish at hm; dsimp only at hm
    by_cases hcf : (cf == cond) = true
    · rw [ite_eq_left hcf] at hm; rcases Option.some.inj hm with ⟨rfl, _⟩
      exact PureIns.mono (Nat.le_succ m) hpre
    · rw [ite_eq_right hcf] at hm; cases hm

private theorem armCmpMemTailIns_pure {k o n setup addr pb dst ci cl}
    (hs : PureIns k setup) (ha : isPureAddrExpr addr = true)
    (h : armCmpMemTailIns o n setup addr pb dst = some (ci, cl)) :
    PureIns (k + 7) ci := by
  have hif : ∀ {α β} (b : Bool) (x y : Option α) (f : α → Option β),
      (if b = true then x.bind f else y.bind f) = (if b = true then x else y).bind f := by
    intro α β b x y f; cases b <;> rfl
  dsimp only [armCmpMemTailIns] at h; simp only [bind] at h; rw [hif] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨ldDir, hld, h⟩
  have hldPure : isPureInstr ldDir = true := by
    by_cases hb : ((n == 8 || n == 16) && armIsSignedCmp o) = true
    · rw [ite_eq_left hb] at hld; exact armLoadSextDirI_pure ha hld
    · rw [ite_eq_right hb] at hld; exact armLoadDirI_pure ha hld
  have hpre : PureIns (k + 1) (setup ++ [ldDir]) := PureIns.append hs (PureIns.single hldPure)
  have fin : ∀ {sq cond}, PureIns 5 sq →
      armCmpSeqFinish (setup ++ [ldDir] ++ sq) cond dst = some (ci, cl) → PureIns (k + 7) ci :=
    fun hsq hfin => by
      have h1 : PureIns (k + 1 + 5 + 1) ci :=
        armCmpSeqFinish_pure (m := k + 1 + 5) hfin (PureIns.append hpre hsq)
      rwa [Nat.add_assoc, Nat.add_assoc] at h1
  by_cases hsw : armCmpMemSwapped o dst = true
  · rw [ite_eq_left hsw] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨sq, hsq, hfin⟩
    exact fin (armCmpMemSwapSeq_pure hsq) hfin
  · rw [ite_eq_right hsw] at h
    cases pb with
    | vec v => exact v.elim
    | gpr r => cases r with
      | SP => cases h
      | reg rb =>
        dsimp only at h
        by_cases hb : (n == 8 || n == 16) = true
        · rw [ite_eq_left hb] at h
          exact fin (PureIns.mono (by decide) (PureIns.single rfl)) h
        · rw [ite_eq_right hb] at h
          exact fin (PureIns.mono (by decide) (PureIns.single rfl)) h
    | imm cb =>
      dsimp only at h
      by_cases hb : (n == 8 || n == 16) = true
      · rw [ite_eq_left hb] at h
        cases hci : armCmpImmIns? .W32 .X17
            (if armIsSignedCmp o = true then cb.signExtend 32 else cb.setWidth 32) with
        | some cmp =>
          rw [hci] at h; exact fin (PureIns.mono (by decide) (armCmpImmIns?_pure hci)) h
        | none =>
          rw [hci] at h
          exact fin (PureIns.append (armMovImmI_pure _ _) (PureIns.single rfl)) h
      · rw [ite_eq_right hb] at h
        cases hci : armCmpImmIns? (armWidthOf n) .X17 cb with
        | some cmp =>
          rw [hci] at h; exact fin (PureIns.mono (by decide) (armCmpImmIns?_pure hci)) h
        | none =>
          rw [hci] at h
          exact fin (PureIns.append (armMovImmI_pure _ _) (PureIns.single rfl)) h

private theorem armCmpMemAddrScrIns_pure {scr sa o n a pb dst ci cl scr' sa'}
    (h : armCmpMemAddrScrIns scr sa o n a pb dst = some (ci, cl, scr', sa')) :
    PureIns 12 ci := by
  dsimp only [armCmpMemAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, h⟩
  cases h
  have hsup := armSetupAddrScr2_pure scr sa scale a
  exact armCmpMemTailIns_pure hsup.1 hsup.2 htail

theorem armCmpMemAddrScr_pureB {scr sa o n a pb dst ci cl scr' sa'}
    (h : armCmpMemAddrScr scr sa o n a pb dst = some (ci, cl, scr', sa')) :
    PureB ci :=
  PureB.of_map4 h fun _ _ _ _ => armCmpMemAddrScrIns_pure

theorem armCmpMem_pureB {o n a pb dst ci cl}
    (h : armCmpMem o n a pb dst = some (ci, cl)) :
    PureB ci :=
  PureB.of_emitCleanPair h fun _ _ hc => by
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armCmpMemAddrScrIns_pure h1

private theorem armCmpMemZextIdxAddrScrIns_pure
    {scr sa o n base idx sc disp pb dst ci cl scr' sa'}
    (h : armCmpMemZextIdxAddrScrIns scr sa o n base idx sc disp pb dst =
      some (ci, cl, scr', sa')) :
    PureIns 8 ci := by
  dsimp only [armCmpMemZextIdxAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, hsup, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, h⟩
  cases h
  have hsup' := armSetupAddrZextScr2_pure hsup
  exact armCmpMemTailIns_pure hsup'.1 hsup'.2 htail

theorem armCmpMemZextIdxAddrScr_pureB
    {scr sa o n base idx sc disp pb dst ci cl scr' sa'}
    (h : armCmpMemZextIdxAddrScr scr sa o n base idx sc disp pb dst =
      some (ci, cl, scr', sa')) :
    PureB ci :=
  PureB.of_map4 h fun _ _ _ _ => armCmpMemZextIdxAddrScrIns_pure

theorem armCmpMemZextIdx_pureB {o n base idx sc disp pb dst ci cl}
    (h : armCmpMemZextIdx o n base idx sc disp pb dst = some (ci, cl)) :
    PureB ci :=
  PureB.of_emitCleanPair h fun _ _ hc => by
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armCmpMemZextIdxAddrScrIns_pure h1

end LeanQbe.T.Arm64
