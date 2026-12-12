module

public import LeanQbe.T.Amd64.IselZeroLemmas
public import LeanQbe.T.Amd64.IselLemmasTestScr
import LeanQbe.T.IselStepAttr

/-!
# x64 Scalar `GprTarget` Proofs — Part 5

Scratch-constant-aware `x64Gpr_opScr_spec`, `x64Gpr_opAddrScr_spec`,
label-cleanliness theorems, and assembled `x64GprSpec` / `x64GprSpecExt`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open LeanQbe.T
open scoped LeanQbe.T.Amd64.IselStep

private theorem frame_set64_one (s : MachineData) (rd : Reg64) (v : BitVec 64) :
    x64Mach.Frame x64CondReads s { s with regs := s.regs.set64 rd v } [rd] [] maskNone :=
  x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
    fun h => hr (List.mem_singleton.mpr h.symm)) rfl (updFlags_of_status_eq rfl _)

private theorem frame_set64_all (s : MachineData) (rd : Reg64) (v : BitVec 64) (st : StatusFlags) :
    x64Mach.Frame x64CondReads s { s with regs := s.regs.set64 rd v, status := st }
      [rd] [] maskAll :=
  x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
    fun h => hr (List.mem_singleton.mpr h.symm)) rfl (updFlags_maskAll _ _)

private theorem dif_neg_p {P : Prop} [inst : Decidable P] (hnp : ¬P) {α : Type}
    (t : P → α) (e : ¬P → α) : @dite α P inst t e = e hnp := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp hnp

private theorem x64ZeroUpper32Op_declassify (pa : PArg Reg64 RegMm CondCode (.bits 32))
    (rd : Reg64) :
    x64ZeroUpper32Op (.declassify (.bits 32)) (pa, ()) (.gpr rd, ()) =
      (match pa with | .imm _ => true | .gpr rs => rs != rd | _ => false) := by
  rw [x64ZeroUpper32Op_bits32]; rfl

private theorem tupDstGprs_one {t : Ty} (pd : PDst Reg64 RegMm CondCode t) :
    @tupDstGprs Reg64 RegMm CondCode [t] (pd, ()) = pd.gprs :=
  List.append_nil _

private theorem opSext_rd_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (m n : Nat)
    {pa : PArg Reg64 RegMm CondCode (.bits m)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec m} {s : MachineData}
    (hz : z32 = true → n = 32 ∧ (m = 8 ∨ m = 16))
    (hc : opSextIns m n pa rd = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits m) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits n) (va.signExtend n) ∧
      (z32 = true → n = 32 → s'.regs.get64 rd = (va.signExtend n).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  cases hmnb : x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (m + 1) n with
  | false => delta opSextIns at hc; rw [hmnb] at hc; cases hc
  | true =>
    have hbd : (m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) ∧ (n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) ∧ m < n ∧
      n ≤ 64 := by
      simp only [Bool.and_eq_true, x64BitWidths, List.contains_eq_mem, decide_eq_true_eq,
        List.mem_cons, List.not_mem_nil, or_false, Nat.ble_eq] at hmnb
      exact ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨hm, hn, hlt, hle64⟩ := hbd
    delta opSextIns at hc; rw [hmnb, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
    have fin (rv : BitVec 64) (hrv : rv.setWidth n = va.signExtend n)
        (hrvz : z32 = true → rv = (va.signExtend n).setWidth 64)
        {s' : MachineData} (hs' : s' = { s with regs := s.regs.set64 rd rv }) :
        GprHolds (s'.regs.get64 rd) (.bits n) (va.signExtend n) ∧
        (z32 = true → n = 32 → s'.regs.get64 rd = (va.signExtend n).setWidth 64) ∧
        s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] maskNone := by
      subst hs'
      exact ⟨⟨hle64, by rw [Reg64s.get64_set64_same, hrv]⟩,
        fun hz1 _ => by rw [Reg64s.get64_set64_same, hrvz hz1],
        rfl, frame_set64_one s rd rv⟩
    cases pa with
    | vec _ => cases hc
    | imm ca =>
      cases hc; rcases hpa with rfl
      simp only [emitClean_cons, emitClean_nil]
      refine x64_wp_step_last (fallsTo_moviD s rd ((ca.signExtend n).setWidth 64)) ?_
      rintro _ rfl
      exact fin _ (by rw [BitVec.setWidth_setWidth_of_le _ hle64, BitVec.setWidth_eq])
        (fun _ => rfl) rfl
    | gpr rs =>
      rcases hm with rfl | rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl | rfl <;>
        try (exfalso; omega)
      all_goals cases hc; simp only [emitClean_cons, emitClean_nil]
      · refine x64_wp_step_last (fallsTo_movsx8 .W32 (.inl rfl) s rd rs) fun _ hs' => ?_
        rw [hpa.2] at hs'
        exact fin ((va.signExtend 32).setWidth 64)
          (by rw [BitVec.setWidth_setWidth_of_le _ (by decide)]
              exact setWidth_signExtend_of_le (by decide) (by decide) va)
          (fun hz1 => absurd (hz hz1).1 (by decide)) hs'
      · refine x64_wp_step_last (fallsTo_movsx8 .W32 (.inl rfl) s rd rs) fun _ hs' => ?_
        rw [hpa.2] at hs'
        simpa using fin ((va.signExtend 32).setWidth 64)
          (by rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq])
          (fun _ => rfl) hs'
      · refine x64_wp_step_last (fallsTo_movsx8 .W64 (.inr rfl) s rd rs) fun _ hs' => ?_
        rw [hpa.2] at hs'
        exact fin (va.signExtend 64) (BitVec.setWidth_eq _)
          (fun hz1 => absurd (hz hz1).1 (by decide)) hs'
      · refine x64_wp_step_last (fallsTo_movsx16 .W32 (.inl rfl) s rd rs) fun _ hs' => ?_
        rw [hpa.2] at hs'
        simpa using fin ((va.signExtend 32).setWidth 64)
          (by rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq])
          (fun _ => rfl) hs'
      · refine x64_wp_step_last (fallsTo_movsx16 .W64 (.inr rfl) s rd rs) fun _ hs' => ?_
        rw [hpa.2] at hs'
        exact fin (va.signExtend 64) (BitVec.setWidth_eq _)
          (fun hz1 => absurd (hz hz1).1 (by decide)) hs'
      · refine x64_wp_step_last (fallsTo_movsx32 s rd rs) fun _ hs' => ?_
        rw [hpa.2] at hs'
        exact fin (va.signExtend 64) (BitVec.setWidth_eq _)
          (fun hz1 => absurd (hz hz1).1 (by decide)) hs'

private theorem opTrunc_rd_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (m n : Nat)
    {pa : PArg Reg64 RegMm CondCode (.bits m)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec m} {s : MachineData}
    (hz : z32 = true → n = 32 ∧ m = 64 ∧ pa ≠ .gpr rd)
    (hc : opTruncIns m n pa rd = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits m) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits n) (va.setWidth n) ∧
      (z32 = true → n = 32 → s'.regs.get64 rd = (va.setWidth n).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  cases hcond : x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (n + 1) m with
  | false => delta opTruncIns at hc; rw [hcond] at hc; cases hc
  | true =>
    have hbd : (n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) ∧ n ≤ m := by
      simp only [Bool.and_eq_true, x64BitWidths, List.contains_eq_mem, decide_eq_true_eq,
        List.mem_cons, List.not_mem_nil, or_false, Nat.ble_eq] at hcond
      exact ⟨by omega, by omega⟩
    obtain ⟨hn, hle⟩ := hbd
    delta opTruncIns at hc; rw [hcond, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc
    have harm (w : Width) (hw : w.bits = n) :
        (match pa with
        | .imm ca => some ([moviI rd ((ca.setWidth n).setWidth 64)], maskNone)
        | .gpr r => if r == rd then some ([], maskNone) else some ([movWI w rd r], maskNone)
        | .vec _ => none) = some (c, clob) →
        _root_.Program.wp (emitClean c) (fun s' =>
          GprHolds (s'.regs.get64 rd) (.bits n) (va.setWidth n) ∧
          (z32 = true → n = 32 → s'.regs.get64 rd = (va.setWidth n).setWidth 64) ∧
          s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
      intro harm; subst hw
      cases pa with
      | vec _ => cases harm
      | imm ca =>
        simp only [Option.some.injEq, Prod.mk.injEq] at harm; rcases harm with ⟨rfl, rfl⟩
        rcases hpa with rfl; simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_last (fallsTo_moviD s rd ((ca.setWidth w.bits).setWidth 64)) ?_
        rintro _ rfl
        exact ⟨(GprHolds.bits_iff w _ _).2
            (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
          fun _ _ => by rw [Reg64s.get64_set64_same], rfl, frame_set64_one s rd _⟩
      | gpr rs =>
        by_cases hrr : rs == rd
        · have heq := (beq_reg64_iff rs rd).1 hrr; subst rs
          simp only [hrr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at harm
          rcases harm with ⟨rfl, rfl⟩
          exact _root_.Program.wp_nil ⟨(GprHolds.bits_iff w _ _).2 (by rw [← hpa.2,
            BitVec.setWidth_setWidth_of_le _ hle]),
            fun hz1 _ => absurd rfl (hz hz1).2.2, rfl, Machine.Frame.refl _ _ _ _ _⟩
        · simp only [hrr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at harm
          rcases harm with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
          refine x64_wp_step_last (fallsTo_movW w s rd rs) ?_
          rintro _ rfl
          exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_movWVal,
              ← hpa.2, BitVec.setWidth_setWidth_of_le _ hle]),
            fun _ hw32 => by
              have hw' : w = .W32 := by cases w <;> simp [Width.bits] at hw32 ⊢
              subst hw'; rw [Reg64s.get64_set64_same]; dsimp only [movWVal]
              rw [← hpa.2, BitVec.setWidth_setWidth_of_le _ hle],
            rfl, frame_set64_one s rd _⟩
    rcases hn with rfl | rfl | rfl | rfl
    · exact harm .W8 rfl (by cases pa <;> exact hc)
    · exact harm .W16 rfl (by cases pa <;> exact hc)
    · exact harm .W32 rfl (by cases pa <;> exact hc)
    · cases hc

private theorem opBswap_rd_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (n : Nat)
    {pa : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec n} {s : MachineData}
    (hz : z32 = true → n = 32) (hc : opBswapIns n pa rd = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits n) (bswapBits va) ∧
      (z32 = true → n = 32 → s'.regs.get64 rd = (bswapBits va).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  have hn : n = 16 ∨ n = 32 ∨ n = 64 := by
    by_cases h16 : n = 16; exact .inl h16
    by_cases h32 : n = 32; exact .inr (.inl h32)
    by_cases h64 : n = 64; exact .inr (.inr h64)
    delta opBswapIns at hc; delta opBswapIns.match_1 at hc
    rw [dif_neg_p h16, dif_neg_p h32, dif_neg_p h64] at hc
    cases pa <;> cases hc
  cases pa with
  | vec _ => rcases hn with rfl | rfl | rfl <;> cases hc
  | imm ca =>
    rcases hpa with rfl
    rcases hn with rfl | rfl | rfl <;> (
      cases hc; simp only [emitClean_cons, emitClean_nil]
      refine x64_wp_step_last (fallsTo_moviD s rd _) ?_
      rintro _ rfl
      exact ⟨⟨by decide, by
        rw [Reg64s.get64_set64_same]
        first
        | exact setWidth_64_setWidth .W16 (bswapBits ca)
        | exact setWidth_64_setWidth .W32 (bswapBits ca)
        | exact BitVec.setWidth_eq (bswapBits ca)⟩,
        (fun _ h32 => by first | (cases h32; done) | rw [Reg64s.get64_set64_same]),
        rfl, frame_set64_one s rd _⟩)
  | gpr rs =>
    rcases hn with rfl | rfl | rfl
    · cases hc
      simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
      refine Program.wp.append (wp_optMovW .W16 s rd rs hpa.2) ?_
      rintro s1 ⟨hrd1, hr1, hm1, hz1, hst1⟩
      refine x64_wp_step_last (fallsTo_rolw8 s1 rd) ?_
      rintro _ ⟨rv, st, hrv, hpf, hzf, hsf, rfl⟩
      exact ⟨⟨by decide, by rw [Reg64s.get64_set64_same, hrv, hrd1]⟩, (fun _ h => by cases h), hm1,
        x64_frame_of_eq (fun r hr => by
          simp only [List.mem_singleton] at hr
          rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hr1 r hr])
          hz1 (updFlags_maskCF_OF (by rw [hpf, hst1]) (by rw [hzf, hst1]) (by rw [hsf, hst1]))⟩
    · cases hc
      simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
      have hpre : _root_.Program.wp (if rs == rd then [] else [movlD rd rs]) (fun s1 =>
          (s1.regs.get64 rd).setWidth 32 = va ∧ (∀ r, r ≠ rd → s1.regs.get64 r = s.regs.get64 r) ∧
          s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧ s1.status = s.status) E s := by
        simpa [movW, movlD] using wp_optMovW .W32 s rd rs hpa.2
      refine Program.wp.append hpre ?_
      rintro s1 ⟨hrd1, hr1, hm1, hz1, hst1⟩
      refine x64_wp_step_last (fallsTo_bswap32 s1 rd) ?_
      rintro _ rfl
      exact ⟨(GprHolds.bits_iff .W32 _ _).2
          (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth .W32, hrd1]),
        fun _ _ => by rw [Reg64s.get64_set64_same, hrd1], hm1,
        x64_frame_of_eq (fun r hr => by
          simp only [List.mem_singleton] at hr
          rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hr1 r hr])
          hz1 (updFlags_of_status_eq hst1 _)⟩
    · cases hc
      simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
      have hpre : _root_.Program.wp (if rs == rd then [] else [movD rd rs]) (fun s1 =>
          (s1.regs.get64 rd).setWidth 64 = va ∧ (∀ r, r ≠ rd → s1.regs.get64 r = s.regs.get64 r) ∧
          s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧ s1.status = s.status) E s := by
        simpa [movW, movD] using wp_optMovW .W64 s rd rs hpa.2
      refine Program.wp.append hpre ?_
      rintro s1 ⟨hrd1, hr1, hm1, hz1, hst1⟩
      refine x64_wp_step_last (fallsTo_bswap64 s1 rd) ?_
      rintro _ rfl
      exact ⟨(GprHolds.bits_iff .W64 _ _).2
          (by rw [Reg64s.get64_set64_same, BitVec.setWidth_eq, ← hrd1, BitVec.setWidth_eq]),
        fun hz1 => absurd (hz hz1) (by decide), hm1,
        x64_frame_of_eq (fun r hr => by
          simp only [List.mem_singleton] at hr
          rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hr1 r hr])
          hz1 (updFlags_of_status_eq hst1 _)⟩

private theorem opCopyBool_rd_wp [Host] {E : Int64 → MachineData → Prop}
    {pa : PArg Reg64 RegMm CondCode .bool} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : Bool} {s : MachineData}
    (hc : opCopyBoolIns pa (.gpr rd) = some (c, clob))
    (hpa : x64Mach.PArgHolds s .bool pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) .bool va ∧
      (x64Gpr.zeroExtOp (.copy .bool) (pa, ()) (.gpr rd, ()) = true →
        AbiGprHolds (s'.regs.get64 rd) .bool va) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  cases pa with
  | vec _ => cases hc
  | imm b0 =>
    exact Program.wp.mono (opCopyBool_zext_spec trivial hc hpa) fun s' ⟨hab, hm, hfr⟩ =>
      ⟨hab.toGprHolds, fun _ => hab, hm, hfr⟩
  | flag cc =>
    cases hc
    have hcc : cc.interp s.status = va := hpa
    refine Program.wp.mono (wp_setccOnly s rd cc) ?_
    rintro s' rfl
    refine ⟨by dsimp only [GprHolds]
               rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64), hcc],
      (fun hz => by cases hz), rfl, frame_set64_one s rd _⟩
  | gpr rs =>
    by_cases hrr : rs == rd
    · have heq := (beq_reg64_iff rs rd).1 hrr; subst rs
      delta opCopyBoolIns at hc; dsimp only at hc
      rw [hrr] at hc; cases hc
      exact _root_.Program.wp_nil ⟨hpa,
        (fun hz => by
          have hf : x64Gpr.zeroExtOp (.copy .bool) (.gpr rd, ()) (.gpr rd, ()) = false := by
            cases rd <;> rfl
          rw [hf] at hz; cases hz),
        rfl, Machine.Frame.refl _ _ _ _ _⟩
    · have hne : rs ≠ rd := fun h => hrr ((beq_reg64_iff rs rd).2 h)
      exact Program.wp.mono (opCopyBool_zext_spec hne hc hpa) fun s' ⟨hab, hm, hfr⟩ =>
        ⟨hab.toGprHolds, fun _ => hab, hm, hfr⟩

private theorem opBoolNot_rd_wp [Host] {E : Int64 → MachineData → Prop}
    {pa : PArg Reg64 RegMm CondCode .bool} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Instr} {clob : FlagMask} {va : Bool} {s : MachineData}
    (hc : opBoolNotIns pa pd = some (c, clob)) (hpa : x64Mach.PArgHolds s .bool pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      x64Mach.PDstHolds s' .bool pd (!va) ∧
      (∀ rd, pd = .gpr rd → x64Gpr.zeroExtOp (.not .bool) (pa, ()) (.gpr rd, ()) = true →
        AbiGprHolds (s'.regs.get64 rd) .bool (!va)) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' pd.gprs [] clob) E s := by
  cases pd with
  | vec _ => cases hc
  | flag ccDst =>
    cases pa with
    | flag ccSrc =>
      delta opBoolNotIns at hc; dsimp only at hc
      cases hcc : ccDst == x64NegCond ccSrc with
      | false => rw [hcc] at hc; cases hc
      | true =>
        rw [hcc] at hc
        have hcc' := (beq_cond_iff ccDst _).1 hcc
        cases hc
        refine _root_.Program.wp_nil
          ⟨?_, (fun _ h => by cases h), rfl, Machine.Frame.refl _ _ _ _ _⟩
        dsimp only [Machine.PDstHolds, Machine.PArgHolds, x64Mach] at hpa ⊢;
          rw [hcc', x64NegCond_interp, hpa]
    | _ => cases hc
  | gpr rd =>
    cases pa with
    | vec _ => cases hc
    | imm b0 =>
      rcases hpa with rfl
      exact Program.wp.mono (opBoolNot_imm_zext_spec hc) fun s' ⟨hab, hm, hfr⟩ =>
        ⟨hab.toGprHolds, fun _ h _ => by cases h; exact hab, hm, hfr⟩
    | flag c0 =>
      cases hc
      have hpa' : c0.interp s.status = va := hpa
      have hcc : (x64NegCond c0).interp s.status = !va := by rw [x64NegCond_interp, hpa']
      refine Program.wp.mono (wp_setccOnly s rd (x64NegCond c0)) ?_
      rintro s' rfl
      refine ⟨by dsimp only [Machine.PDstHolds, x64Mach, GprHolds]
                 rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64), hcc],
        (fun _ h hz => by cases h; cases hz), rfl, frame_set64_one s rd _⟩
    | gpr rs =>
      delta opBoolNotIns at hc; dsimp only at hc
      have hnz : x64Gpr.zeroExtOp (.not .bool) (.gpr rs, ()) (.gpr rd, ()) = false := rfl
      by_cases hrs : rs == rd
      · have heq := (beq_reg64_iff rs rd).1 hrs; subst rs
        simp only [hrs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_last (fallsTo_xor8_one s rd) ?_
        rintro _ ⟨st', _, rfl⟩
        have hxa : ((s.regs.get64 rd).setWidth 8 ^^^ 1#8) = BitVec.ofNat 8 (!va).toNat := by
          rw [show (s.regs.get64 rd).setWidth 8 = BitVec.ofNat 8 va.toNat from hpa]
          cases va <;> rfl
        exact ⟨by dsimp only [Machine.PDstHolds, x64Mach, GprHolds]
                  rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64), hxa],
          (fun _ heq hz => by cases heq; rw [hnz] at hz; cases hz), rfl, frame_set64_all s rd _ st'⟩
      · simp only [hrs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        refine x64_wp_step_dir (fallsTo_movzx8 s rd rs) ?_
        rintro _ rfl
        refine x64_wp_step_last (fallsTo_xor8_one _ rd) ?_
        rintro _ ⟨st', _, rfl⟩
        have hs1 : (((s.regs.set64 rd
          (((s.regs.get64 rs).setWidth 8).setWidth 64))).get64 rd).setWidth 8 =
            BitVec.ofNat 8 va.toNat := by
          rw [Reg64s.get64_set64_same, BitVec.setWidth_setWidth_of_le _ (by decide),
            BitVec.setWidth_eq]; exact hpa
        have hxa : (((s.regs.set64 rd
          (((s.regs.get64 rs).setWidth 8).setWidth 64)).get64 rd).setWidth 8 ^^^ 1#8) =
            BitVec.ofNat 8 (!va).toNat := by rw [hs1]; cases va <;> rfl
        exact ⟨by dsimp only [Machine.PDstHolds, x64Mach, GprHolds]
                  rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64), hxa],
          (fun _ heq hz => by cases heq; rw [hnz] at hz; cases hz), rfl,
          x64_frame_of_eq (fun r hr => by
            change r ∉ [rd] at hr; simp only [List.mem_singleton] at hr
            rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr),
              Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr)]) rfl (updFlags_maskAll _ _)⟩

private theorem opBoolBin_gprImm_rd_wp [Host] {E : Int64 → MachineData → Prop}
    (op : Bool → Bool → Bool) (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    (bvOp : BitVec 8 → BitVec 8 → BitVec 8) (hcomm : ∀ x y, op x y = op y x)
    (fb : ∀ dst src s0, Directive.FallsTo (ins8 (insFn (.reg (b8 dst)) (.reg (b8 src)))) s0
      (fun s' => ∃ status, status.zf = decide (bvOp ((s0.regs.get64 dst).setWidth 8)
          ((s0.regs.get64 src).setWidth 8) = 0#8) ∧
        s' = { s0 with regs := s0.regs.set64 dst ((s0.regs.get64 dst).replaceLow
          (bvOp ((s0.regs.get64 dst).setWidth 8) ((s0.regs.get64 src).setWidth 8))), status }))
    (hrel : ∀ a b : Bool,
      bvOp (BitVec.ofNat 8 a.toNat) (BitVec.ofNat 8 b.toNat) = BitVec.ofNat 8 (op a b).toNat)
    {pa pb : PArg Reg64 RegMm CondCode .bool} {rd : Reg64} {c : List Instr} {clob : FlagMask}
    {va vb : Bool} {s : MachineData}
    (hkept : (∃ ra rb, pa = .gpr ra ∧ pb = .gpr rb) ∨ (∃ a b, pa = .imm a ∧ pb = .imm b))
    (hc : opBoolBinIns op insFn pa pb (.gpr rd) = some (c, clob))
    (hpa : x64Mach.PArgHolds s .bool pa va) (hpb : x64Mach.PArgHolds s .bool pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) .bool (op va vb) ∧
      ((∀ a b, pa = .imm a → pb = .imm b → False) → False → True) ∧
      (x64HasAllImm (sig :=
        [.bool, .bool]) (pa, pb, ()) = true → AbiGprHolds (s'.regs.get64 rd) .bool (op va vb)) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  rcases hkept with ⟨ra, rb, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · have step (d1 d2 : Reg64) (x y : Bool) (hd1 :
    (s.regs.get64 d1).setWidth 8 = BitVec.ofNat 8 x.toNat)
        (hd2 : (s.regs.get64 d2).setWidth 8 = BitVec.ofNat 8 y.toNat)
        (hr_eq : d1 = rd) (hc_eq : c = [x64InsI .W8 (insFn (.reg (b8 rd)) (.reg (b8 d2)))])
          (hcl : clob = maskAll)
        (Q : Prop) (hq : Q) :
        _root_.Program.wp (emitClean c) (fun s' =>
          GprHolds (s'.regs.get64 rd) .bool (op x y) ∧
          Q ∧ (x64HasAllImm (sig :=
            [.bool, .bool]) (.gpr ra, .gpr rb, ()) = true →
              AbiGprHolds (s'.regs.get64 rd) .bool (op x y)) ∧
          s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
      cases hr_eq; subst hc_eq hcl; simp only [emitClean_cons, emitClean_nil]
      refine x64_wp_step_last (fb rd d2 s) ?_
      rintro _ ⟨st, _, rfl⟩
      refine ⟨?_, hq, (fun hz => by cases hz), rfl, frame_set64_all s rd _ st⟩
      dsimp only [GprHolds]
      rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64), hd1, hd2, hrel]
    delta opBoolBinIns at hc; dsimp only at hc
    by_cases har : ra == rd
    · have heq := (beq_reg64_iff ra rd).1 har; subst ra
      simp only [har, ↓reduceIte] at hc; delta boolBinSelfIns at hc; dsimp only at hc
      cases hc
      exact step rd rb va vb hpa hpb rfl rfl rfl _ (fun _ _ => trivial)
    · simp only [har, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases hbr : rb == rd
      · have heq := (beq_reg64_iff rb rd).1 hbr; subst rb
        simp only [hbr, ↓reduceIte] at hc; delta boolBinSelfIns at hc; dsimp only at hc
        cases hc
        rw [hcomm]; exact step rd ra vb va hpb hpa rfl rfl rfl _ (fun _ _ => trivial)
      · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hc
        delta boolBinDstIns at hc; dsimp only at hc; delta boolArgTo8I at hc; dsimp only at hc
        cases hc; simp only [emitClean_cons, emitClean_nil]
        have hrb_ne : rb ≠ rd := fun h => hbr ((beq_reg64_iff rb rd).2 h)
        refine x64_wp_step_dir (fallsTo_boolArgTo8 s rd
          (show boolArgTo8I rd (.gpr ra) = some (x64InsI .W8 (.mov (.reg (b8 rd)) (.reg
            (b8 ra)))) from rfl) hpa) ?_
        rintro _ ⟨rv1, hrv1, rfl⟩
        refine x64_wp_step_last (fb rd rb _) ?_
        rintro _ ⟨st, _, rfl⟩
        have hs1d : ((s.regs.set64 rd rv1).get64 rd).setWidth 8 = BitVec.ofNat 8 va.toNat := by
          rw [Reg64s.get64_set64_same, hrv1]
        have hs1b : ((s.regs.set64 rd rv1).get64 rb).setWidth 8 = BitVec.ofNat 8 vb.toNat := by
          rw [Reg64s.get64_set64_of_ne _ rd rb _ hrb_ne.symm]; exact hpb
        refine ⟨?_, (fun _ _ => trivial), (fun hz => by cases hz), rfl,
          x64_frame_of_eq (fun r hr => by
            simp only [List.mem_singleton] at hr
            rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr),
              Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr)]) rfl (updFlags_maskAll _ _)⟩
        dsimp only [GprHolds]
        rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide : 8 ≤ 64), hs1d, hs1b, hrel]
  · rcases hpa with rfl; rcases hpb with rfl; cases hc
    simp only [emitClean_cons, emitClean_nil]
    refine x64_wp_step_last (fallsTo_moviD s rd (BitVec.ofNat 64 (op a b).toNat)) ?_
    rintro _ rfl
    exact ⟨by dsimp only [GprHolds]; rw [Reg64s.get64_set64_same]; cases op a b <;> rfl,
       (fun h => (h a b rfl rfl).elim),
       (fun _ => by dsimp only [AbiGprHolds]; rw [Reg64s.get64_set64_same]), rfl,
       frame_set64_one s rd _⟩

private def z32Select (w : Width) (pc : PArg Reg64 RegMm CondCode .bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : Bool :=
  (w == .W32) && match pc with
    | .imm b => (match if b then pa else pb with
      | .imm _ => true | .gpr rs => rs != rd | _ => false)
    | .flag _ | .gpr _ => (match pa, pb with
      | .gpr ra, .gpr rb => !(ra == rb && ra == rd)
      | _, _ => true)
    | _ => false

private def z32Shift (w : Width) (pb : PArg Reg64 RegMm CondCode (.bits w.bits)) : Bool :=
  (w == .W32) && match pb with | .imm cb => cb.toNat % 32 != 0 | .gpr _ => true | _ => false

private def z32CopyBits {n : Nat} (w : Width) (pa : PArg Reg64 RegMm CondCode (.bits n))
    (rd : Reg64) : Bool :=
  (w == .W32) && match pa with | .imm _ => true | .gpr rs => rs != rd | _ => false

private theorem x64Gpr_opScr_select_wp [Host] {E : Int64 → MachineData → Prop}
    {scr : List (Reg64 × BitVec 64)} {n : Nat}
    {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vc : Bool} {va vb : BitVec n} {s : MachineData}
    (hw : withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) (fun w (p, q) =>
        match pc with
        | .imm b => (opCopyBitsIns w (if b then p else q) rd).map fun (c, cl) => (c, cl, scr)
        | .flag cc => selectFlagSeqScrIns scr w cc p q rd
        | .gpr rc =>
          let fast? : Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
            match p, q with
            | .imm ca, .imm cb => (selectGprMaskIns w rc ca cb rd).map fun (c, cl) => (c, cl, scr)
            | _, _ => none
          match fast? with
          | some res => some res
          | none =>
            (selectFlagSeqScrIns scr w .nz p q rd).map fun (c, _, scr1) =>
              (x64InsI .W8 (.test (.reg (b8 rc)) (.reg (b8 rc))) :: c, maskAll, scr1)
        | .vec _ => none) = some (ci, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bool, .bits n, .bits n]) (pc, pa, pb, ()), r ∉ x64Scratch)
    (hrd_sc : rd ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hc' : x64Mach.PArgHolds s .bool pc vc)
    (ha : x64Mach.PArgHolds s (.bits n) pa va)
    (hb : x64Mach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits n) (if vc then va else vb) ∧
      (x64Gpr.zeroExtOp (.select (.bits n)) (pc, pa, pb, ()) (PDst.gpr rd, ()) = true →
        AbiGprHolds (x64Mach.getGpr s' rd) (.bits n) (if vc then va else vb)) ∧
      x64Mach.mem s' = x64Mach.mem s ∧
      x64Mach.Frame x64CondReads s s' ([rd] ++ x64Scratch) [] clob ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  refine withWidth_elim hw fun w hn hw' => ?_; subst hn
  let z32 : Bool := z32Select w pc pa pb rd
  have hz32_fn : z32 = true → w = .W32 ∧ ∀ ra, ¬(pa = .gpr ra ∧ pb = .gpr ra ∧ ra = rd) := by
    intro hz1
    obtain ⟨hw', hm'⟩ := Bool.and_eq_true_iff.mp hz1
    refine ⟨by cases w <;> simp at hw' <;> rfl, fun ra ⟨h1, h2, h3⟩ => ?_⟩
    subst h1; subst h2; subst h3
    cases pc with
    | imm b => cases b <;> simp at hm'
    | flag _ | gpr _ => simp at hm'
    | vec _ => cases hm'
  have hz_abi : ∀ (s' : MachineData), (z32 = true → w = .W32 →
    s'.regs.get64 rd = (if vc then va else vb).setWidth 64) →
      x64Gpr.zeroExtOp (.select (.bits w.bits)) (pc, pa, pb, ()) (.gpr rd, ()) = true →
      AbiGprHolds (s'.regs.get64 rd) (.bits w.bits) (if vc then va else vb) := by
    intro s' hzv hze
    have hw32 : w = .W32 := by
      cases w <;> first | rfl | cases hze
    have hzu : x64ZeroUpper32Op (.select (.bits w.bits)) (pc, pa, pb, ()) (.gpr rd, ()) = true := by
      dsimp only [x64Gpr] at hze; delta x64ZeroExtOp at hze; dsimp only at hze
      cases hx : x64ZeroUpper32Op (.select (.bits w.bits)) (pc, pa, pb, ()) (.gpr rd, ()) <;>
        rw [hx] at hze <;> first | rfl | cases hze
    have hz1 : z32 = true := by
      subst hw32; rw [x64ZeroUpper32Op_bits32] at hzu
      dsimp only [z32, z32Select]; rw [show (Width.W32 == .W32) = true from rfl, Bool.true_and]
      cases pc with
      | vec _ => exact hzu
      | flag _ | gpr _ => cases pa <;> cases pb <;> exact hzu
      | imm b => cases b <;> cases pa <;> cases pb <;> exact hzu
    exact ⟨width_bits_le_64 w, hzv hz1 hw32⟩
  cases pc with
  | vec _ => simp at hw'
  | imm b0 =>
    rcases hc' with rfl
    rcases Option.map_eq_some_iff.mp hw' with ⟨⟨c0, cl0⟩, hc0', hmk⟩
    simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
    have hpa' : x64Mach.PArgHolds s (.bits w.bits) (if b0 then pa else pb)
      (if b0 then va else vb) := by
      cases b0 <;> assumption
    have hne : z32 = true → w = .W32 ∧ (if b0 then pa else pb) ≠ .gpr rd := fun hz1 => by
      obtain ⟨hw32b, hmt⟩ := Bool.and_eq_true_iff.mp hz1
      refine ⟨by cases w <;> simp at hw32b <;> rfl, fun heq => ?_⟩
      dsimp only at hmt; rw [heq] at hmt; simp at hmt
    refine Program.wp.mono (opCopyBits_rd_wp z32 w hne hc0' hpa') ?_
    rintro s' ⟨hhold, hzv, hm, hfr⟩
    exact ⟨hhold, hz_abi s' hzv, hm,
      hfr.weaken (fun _ hr => by simp only [List.mem_singleton] at hr; subst hr; simp)
        (fun _ hf => hf) (by simp),
      scrOk_mono hscr fun r hr => hfr.1 r
        fun hm' => hrd_sc (by simp only [List.mem_singleton] at hm'; exact hm' ▸ hr)⟩
  | flag cc =>
    have hcc : cc.interp s.status = vc := hc'
    refine Program.wp.mono (selectFlagSeqScr_wp z32 w cc scr hz32_fn hw' hrd_sc
      (arg3_not_sc hargs) hscr ha hb) ?_
    rintro s' ⟨hrd', hzv, hfr, hm, hz', huf', hsc'⟩
    rw [hcc] at hrd' hzv
    exact ⟨(GprHolds.bits_iff w _ _).2 hrd', hz_abi s' hzv, hm,
      x64_frame_of_eq (fun r hr => hfr r hr) hz' huf', hsc'⟩
  | gpr rc =>
    have hfallback (hfb : (selectFlagSeqScrIns scr w .nz pa pb rd).map
        (fun (c, _, scr1) =>
          (x64InsI .W8 (.test (.reg (b8 rc)) (.reg (b8 rc))) :: c, maskAll, scr1)) =
        some (ci, clob, scrOut)) :
        _root_.Program.wp (emitClean ci) (fun s' =>
          GprHolds (s'.regs.get64 rd) (.bits w.bits) (if vc then va else vb) ∧
          (x64Gpr.zeroExtOp (.select (.bits w.bits)) (.gpr rc, pa, pb, ())
            (PDst.gpr rd, ()) = true →
            AbiGprHolds (x64Mach.getGpr s' rd) (.bits w.bits) (if vc then va else vb)) ∧
          x64Mach.mem s' = x64Mach.mem s ∧
          x64Mach.Frame x64CondReads s s' ([rd] ++ x64Scratch) [] clob ∧
          ScrOk x64Mach x64Scratch scrOut s') E s := by
      rcases Option.map_eq_some_iff.mp hfb with ⟨⟨seq, cl0, scr1⟩, hseq, hmk⟩
      simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
      simp only [emitClean_cons]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_testb_self s rc hc')) ?_
      rintro s1 ⟨st', rfl, hnz⟩
      have hscr1 : ScrOk x64Mach x64Scratch scr { s with status := st' } := hscr
      have ha1 : x64Mach.PArgHolds { s with status := st' } (.bits w.bits) pa va := by cases pa <;>
        exact ha
      have hb1 : x64Mach.PArgHolds { s with status := st' } (.bits w.bits) pb vb := by cases pb <;>
        exact hb
      refine Program.wp.mono (selectFlagSeqScr_wp z32 w .nz scr hz32_fn hseq hrd_sc
        (fun r hr => arg3_not_sc hargs r (List.mem_cons_of_mem rc hr)) hscr1 ha1 hb1) ?_
      rintro s2 ⟨hrd2, hzv2, hfr2, hm2, hz2, _, hsc2⟩
      rw [hnz] at hrd2 hzv2
      exact ⟨(GprHolds.bits_iff w _ _).2 hrd2, hz_abi s2 hzv2, hm2,
        x64_frame_of_eq (fun r hr => hfr2 r hr) hz2 (updFlags_maskAll _ _), hsc2⟩
    dsimp only at hw'
    cases pa with
    | gpr _ | vec _ => exact hfallback hw'
    | imm ca =>
      cases pb with
      | gpr _ | vec _ => exact hfallback hw'
      | imm cb =>
        rcases ha with rfl; rcases hb with rfl
        dsimp only at hw'
        cases hgm : selectGprMaskIns w rc ca cb rd with
        | none => rw [hgm] at hw'; exact hfallback hw'
        | some p =>
          rcases p with ⟨c0, cl0⟩
          rw [hgm] at hw'
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hw'
          rcases hw' with ⟨rfl, rfl, rfl⟩
          refine Program.wp.mono (wp_selectGprMask_z z32 w rc hgm hc') ?_
          rintro s' ⟨hrd', hzv, hfr, hm, hz', huf'⟩
          exact ⟨(GprHolds.bits_iff w _ _).2 hrd', hz_abi s' hzv, hm,
            x64_frame_of_eq (fun r hr => hfr r fun hm' => hr (List.mem_append_left _ hm'))
              hz' huf',
            scrOk_mono hscr fun r hr => hfr r fun hm' => hrd_sc (List.mem_singleton.mp hm' ▸ hr)⟩

private abbrev OpScrGoal (h : x64Mach.Host) (k : Nat) {sig rs : List Ty}
    (code : OpCode sig rs) (pas : Tup (PArg Reg64 RegMm CondCode) sig)
    (dsts : Tup (PDst Reg64 RegMm CondCode) rs) (vs : Tup Val sig) (P : Tup Val rs → Prop)
    (c : List Directive) (clob : FlagMask) (scrOut : List (Reg64 × BitVec 64))
    (s : MachineData) (post : MachineState → Prop) : Prop :=
  x64Mach.FallsTo x64Gpr.condReads h k c (tupDstGprs dsts ++ x64Scratch) [] clob s
    (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs ∧
        (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
          x64Gpr.zeroExtOp code pas dsts = true →
          AbiGprHolds (x64Mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
        (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
            {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
          pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
          x64Gpr.cmpFlagsOut? co w pa pb pd = some lf →
          FlagCmpOk x64Mach x64Gpr s'
            (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
            (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
      x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s') post

private theorem finishRd_scr {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hscr : ScrOk x64Mach x64Scratch scr s)
    {m : Nat} {hm : rs = [.bits m]} {rd : Reg64} {ci : List Instr} {v : BitVec m}
    (hc_eq : c = emitClean ci) (hdsts : dsts = hm ▸ (.gpr rd, ()))
    (hrd_sc : rd ∉ x64Scratch)
    (hp : P (hm ▸ (v, ())))
    (hwp' : ∀ [Host] (E : Int64 → MachineData → Prop), _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits m) v ∧
      (x64Gpr.zeroExtOp code pas (hm ▸ (.gpr rd, ())) = true →
        s'.regs.get64 rd = v.setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s)
    (hscr_eq : scrOut = scr) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  subst hm hc_eq hdsts hscr_eq
  refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (hwp' _) ?_
  rintro s' ⟨hhold, hzv, hm, hfr⟩
  have hfr' : x64Mach.Frame x64CondReads s s' ([rd] ++ x64Scratch) [] clob :=
    ⟨hfr.1.mono (fun _ hr => List.mem_append_left x64Scratch hr), hfr.2.1, hfr.2.2⟩
  refine ⟨⟨⟨(v, ()), hp, TRel.cons hhold .nil, ?_, ?_⟩, hm,
      scrOk_mono hscr fun r hr => hfr.1 r
        fun hm' => hrd_sc (by simp only [List.mem_singleton] at hm'; exact hm' ▸ hr)⟩,
    hfr'⟩
  · intro t0 ht rd' hd' hz
    cases ht; cases hd'
    exact ⟨hhold.1, hzv hz⟩
  · intro co w _ _ _ _ _ h2; cases h2

private def isBitsCmp : {sig rs : List Ty} → OpCode sig rs → Bool
  | [_, _], [_], .cmp _ (.bits _) .bool _ => true
  | _, _, _ => false

private theorem not_cmp_of_isBitsCmp_false {sig rs : List Ty} {code : OpCode sig rs}
    (hf : isBitsCmp code = false) {co : CmpOp} {w : Nat}
    {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
    (he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)) : False := by
  subst h1 h2 he; cases hf

private theorem finishEmpty_scr {h : x64Mach.Host} {k : Nat}
    {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P)
    (hf : isBitsCmp code = false)
    (hc0' : x64Gpr.op code pas dsts vh = some (c, clob)) (hscr0 : scrOut = []) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  subst hscr0
  by_cases hz : ∃ t0, ∃ ht : rs = [t0], ∃ rd, dsts = ht ▸ (.gpr rd, ()) ∧
    x64Gpr.zeroExtOp code pas dsts = true
  · obtain ⟨t0, ht, rd, hd, hze⟩ := hz; subst ht; subst hd
    have hrd : rd ∉ x64Scratch := dst_gpr_not_sc hdst
    exact fun hinf kont => x64Gpr_op_zext hze hc0' hargs hrd hvs hwp hinf
      fun s' ⟨⟨rv, hp, hab⟩, hm⟩ hfr =>
        kont s' ⟨⟨(rv, ()), hp, TRel.cons hab.toGprHolds .nil,
          fun {_} ht' rd' hd' _ => by cases ht'; cases hd'; exact hab,
          fun {_ _ _ _ _ _} h1 h2 he _ _ _ =>
            (not_cmp_of_isBitsCmp_false (h1 := h1) (h2 := h2) hf he).elim⟩,
          hm, fun _ hp => by cases hp⟩ hfr
  · exact fun hinf kont => x64Gpr_op_spec hc0' hargs hdst hvs hwp hinf
      fun s' ⟨⟨rvs, hp, htr⟩, hm⟩ hfr =>
        kont s' ⟨⟨rvs, hp, htr,
          fun {_} ht' rd' hd' hze => absurd ⟨_, ht', rd', hd', hze⟩ hz,
          fun {_ _ _ _ _ _} h1 h2 he _ _ _ =>
            (not_cmp_of_isBitsCmp_false (h1 := h1) (h2 := h2) hf he).elim⟩,
          hm, fun _ hp => by cases hp⟩ hfr

private theorem x64Gpr_opScr_bin_wp [Host] {E : Int64 → MachineData → Prop}
    {scr : List (Reg64 × BitVec 64)} {n : Nat} {ak : AluBinKind}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64} {vh : VariantHint}
    {ci : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec n} {s : MachineData}
    (hw : withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) (fun w (p, q) =>
        opBinScrIns scr w ak p q rd vh) = some (ci, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ x64Scratch)
    (hrd_sc : rd ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (ha : x64Mach.PArgHolds s (.bits n) pa va)
    (hb : x64Mach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits n) (ak.eval va vb) ∧
      (n = 32 → s'.regs.get64 rd = (ak.eval va vb).setWidth 64) ∧
      x64Mach.mem s' = x64Mach.mem s ∧
      x64Mach.Frame x64CondReads s s' ([rd] ++ x64Scratch) [] clob ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  refine withWidth_elim hw fun w hn hw' => ?_; subst hn
  refine Program.wp.mono (opBinScr_wp (decide (w = .W32)) w ak scr
    (fun h => of_decide_eq_true h) hw' hrd_sc (arg2_not_sc hargs) hscr ha hb) ?_
  rintro s' ⟨⟨hp, _⟩, hsc'⟩
  refine ⟨hp.1, fun hw32 => ?_, hp.2.1, hp.2.2.1, hsc'⟩
  have hw32' : w = .W32 := by cases w <;> simp [Width.bits] at hw32 ⊢
  subst hw32'; exact hp.2.2.2 rfl rfl

private theorem scrOk_bitcnt {bk : BitcntKind} {rd : Reg64} {clob : FlagMask}
    {scr : List (Reg64 × BitVec 64)} {s s' : MachineData}
    (hscr : ScrOk x64Mach x64Scratch scr s) (hrd_sc : rd ∉ x64Scratch)
    (hfr : x64Mach.Frame x64CondReads s s' (if bk == .cls then [rd, .r11] else [rd]) [] clob) :
    ScrOk x64Mach x64Scratch (if bk == .cls then x64ScrKill [.r11] scr else scr) s' := by
  cases bk with
  | cls =>
    refine scrOk_kill hscr fun r hr hnot => hfr.1 r fun hm' => ?_
    change r ∈ [rd, .r11] at hm'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl
    · exact hrd_sc hr
    · exact hnot List.mem_cons_self
  | _ =>
    exact scrOk_mono hscr fun r hr => hfr.1 r fun hm' => by
      change r ∈ [rd] at hm'; simp only [List.mem_singleton] at hm'; exact hrd_sc (hm' ▸ hr)

private theorem bcClob_sub_dst (bk : BitcntKind) (rd : Reg64) {r : Reg64}
    (hr : r ∈ (if bk == .cls then [rd, .r11] else [rd])) : r ∈ [rd] ++ x64Scratch := by
  cases bk with
  | cls =>
    change r ∈ [rd, .r11] at hr
    simp only [x64Scratch, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp
  | _ =>
    change r ∈ [rd] at hr; simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self

private theorem finishBc_scr {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    {w : Width} (bk : BitcntKind)
    (hsig : sig = [.bits w.bits]) (hrs : rs = [.bits w.bits])
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {va : BitVec w.bits}
    {rd : Reg64} {ci : List Instr}
    (hc_eq : c = emitClean ci) (hpas : pas = hsig ▸ (pa, ())) (hvs_eq : vs = hsig ▸ (va, ()))
    (hdsts : dsts = hrs ▸ (.gpr rd, ()))
    (hrd_sc : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (ha : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hw' : opBitcntIns w bk pa rd = some (ci, clob))
    (hwp0 : P (hrs ▸ (bk.eval w va, ())))
    (hs_scr : (if bk == .cls then x64ScrKill [.r11] scr else scr) = scrOut)
    (hze_false : w ≠ .W32 → x64Gpr.zeroExtOp code pas dsts = false) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  subst hsig hrs hc_eq hpas hvs_eq hdsts hs_scr
  by_cases hw32 : w = .W32
  · subst hw32
    refine x64_fallsTo_of_wp fun {_} _ =>
      Program.wp.mono (opBitcnt_scr_zero32_spec bk hw' hargs ha) ?_
    rintro s' ⟨hhold, hm, hfr, hzv⟩
    exact ⟨⟨⟨(_, ()), hwp0, TRel.cons hhold .nil,
      fun {_} ht rd' hd' _ => by cases ht; cases hd'; exact ⟨by decide, hzv rfl rfl⟩,
      fun {_ _ _ _ _ _} _ h2 => by cases h2⟩, hm, scrOk_bitcnt hscr hrd_sc hfr⟩,
      hfr.weaken (fun _ hr => bcClob_sub_dst bk rd hr) (fun _ hf => hf) (by simp)⟩
  · refine x64_fallsTo_of_wp fun {_} _ =>
      Program.wp.mono (opBitcnt_scr_spec w bk hw' hrd_sc hargs ha) ?_
    rintro s' ⟨hhold, hm, hfr, _⟩
    exact ⟨⟨⟨(_, ()), hwp0, TRel.cons hhold .nil,
      (fun {_} ht rd' hd' hze => by
        cases ht; cases hd'; rw [hze_false hw32] at hze; cases hze),
      (fun {_ _ _ _ _ _} _ h2 => by cases h2)⟩, hm, scrOk_bitcnt hscr hrd_sc hfr⟩,
      hfr.weaken (fun _ hr => bcClob_sub_dst bk rd hr) (fun _ hf => hf) (by simp)⟩

private theorem opScr_ofBool_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {n : Nat} {sig rs : List Ty}
    (hsig : sig = [.bool]) (hrs : rs = [.bits n]) {code : OpCode sig rs}
    (hcode : code = hsig ▸ hrs ▸ .ofBool n)
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op code pas dsts vh).map (fun (c, cl) => (c, cl, scr)) = some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  subst hsig hrs hcode
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0
  cases pd with
  | vec _ => dsimp only [x64OpIns] at hc; cases hc
  | gpr rd =>
    delta x64OpIns at hc; dsimp only at hc
    cases hnw : x64BitWidths.contains n with
    | false => rw [hnw] at hc; cases hc
    | true =>
      rw [hnw] at hc
      dsimp only [OpCode.wp] at hwp
      obtain ⟨w, hn⟩ : ∃ w : Width, n = w.bits := by
        rcases mem_x64BitWidths hnw with rfl | rfl | rfl | rfl
        · exact ⟨.W8, rfl⟩
        · exact ⟨.W16, rfl⟩
        · exact ⟨.W32, rfl⟩
        · exact ⟨.W64, rfl⟩
      subst hn
      exact finishRd_scr hscr (m := w.bits) (hm := rfl) rfl rfl (dst_gpr_not_sc hdst) hwp
        (fun {_} _ => Program.wp.mono (opOfBool_zext_spec w hc ha)
          fun s' ⟨hab, hm, hfr⟩ => ⟨hab.toGprHolds, fun _ => hab.2, hm, hfr⟩) rfl

private theorem opScr_rot_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (isRight : Bool) (t : Ty) {sig rs : List Ty}
    (hsig : sig = [t, t]) (hrs : rs = [t])
    (letRot : OpCode [t, t] [t])
    (hrot : letRot = if isRight then (.rotr t : OpCode [t, t] [t]) else .rotl t)
    {code : OpCode sig rs} (hcode : code = hsig ▸ hrs ▸ letRot)
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr code pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  subst hsig hrs hcode hrot
  cases t with
  | bool | float _ | pair _ _ =>
    cases isRight <;> (
      delta x64OpScr at hc0; dsimp only at hc0
      rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨_, _⟩, h0, _⟩
      dsimp only [x64Op, emitCleanPair, Option.map, x64OpIns] at h0; cases h0)
  | bits n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    obtain ⟨ha, hb⟩ := trel2 hvs
    have hm0 : (x64Op (if isRight then (.rotr (.bits n) : OpCode _ _) else .rotl (.bits n))
        (pa, pb, ()) (pd, ()) vh).map
        (fun (c0, cl0) => (c0, cl0, match pb with | .imm _ => scr | _ => [])) =
        some (c, clob, scrOut) := by
      cases isRight <;> cases pb <;> exact hc0
    rcases Option.map_eq_some_iff.mp hm0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
    rcases Prod.mk.inj hmk with ⟨rfl, hmk⟩; rcases Prod.mk.inj hmk with ⟨rfl, hscr_eq⟩
    cases pb with
    | gpr _ | vec _ =>
      dsimp only at hscr_eq
      exact finishEmpty_scr hargs hdst hvs hwp (by cases isRight <;> rfl) h0 hscr_eq.symm
    | imm cb =>
      rcases hb with rfl; dsimp only at hscr_eq; subst hscr_eq
      dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0
      cases pd with
      | vec _ => cases isRight <;> (dsimp only [x64OpIns] at hc; cases hc)
      | gpr rd =>
        let sk : ShiftKind := if isRight then .rotr else .rotl
        have hw0 : withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
            PArg Reg64 RegMm CondCode (.bits k)) n (pa, .imm cb)
            (fun w (p, q) => opShiftIns w sk p q rd) = some (ci, cl0) := by
          cases isRight <;> exact hc
        refine withWidth_elim hw0 fun w hn hw => ?_; subst hn
        have hwp0 : P (sk.eval va (cb.toNat % w.bits), ()) := by
          cases isRight <;> (dsimp only [sk, ShiftKind.eval, OpCode.wp, lift2] at hwp ⊢; exact hwp)
        let z32 := decide (w = .W32 && cb.toNat % 32 != 0)
        have hne : z32 = true → w = .W32 ∧ cb.toNat % 32 ≠ 0 := fun hz1 => by
          simp only [z32, decide_eq_true_eq, Bool.and_eq_true] at hz1
          exact ⟨of_decide_eq_true (by simpa using hz1.1), bne_iff_ne.mp hz1.2⟩
        exact finishRd_scr hscr (m := w.bits) (hm := rfl) rfl rfl (dst_gpr_not_sc hdst) hwp0
          (fun {_} _ => Program.wp.mono (opShift_imm_rd_wp z32 w sk hne hw ha)
            fun s' ⟨hg, hzv, hm, hfr⟩ => ⟨hg, fun hze => by
              have hw32 : w = .W32 := by
                cases isRight <;> cases w <;> first | rfl | cases hze
              subst hw32
              have ite_tf : ∀ b : Bool, (if b = true then true else false) = true → b = true :=
                fun b h => by cases b <;> cases h <;> rfl
              cases isRight <;> (
                simp only [Bool.false_eq_true, ↓reduceIte] at hze
                dsimp only [x64Gpr] at hze; delta x64ZeroExtOp at hze; try dsimp only at hze
                have hze' := ite_tf _ hze
                first | rw [x64ZeroUpper32Op_rotl] at hze' | rw [x64ZeroUpper32Op_rotr] at hze'
                exact hzv (by
                  dsimp only [z32]
                  rw [show decide (Width.W32 = Width.W32) = true from rfl, Bool.true_and]
                  exact hze') rfl),
            hm, hfr⟩) rfl

private theorem scrOk_funnel {w : Width} {isRight : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {cb : BitVec w.bits} {rd : Reg64}
    {clob : FlagMask} {scr : List (Reg64 × BitVec 64)} {s s' : MachineData}
    (hscr : ScrOk x64Mach x64Scratch scr s) (hrd_sc : rd ∉ x64Scratch)
    (hfr : x64Mach.Frame x64CondReads s s'
      (if cb.toNat % w.bits == 0 then [rd]
       else funnelImmClobRegs w (if isRight then pb else pa) (if isRight then pa else pb) rd)
      [] clob) :
    ScrOk x64Mach x64Scratch (x64FunnelImmScr isRight pa pb (.imm cb) rd scr) s' := by
  cases h0 : cb.toNat % w.bits == 0 with
  | true =>
    rw [h0] at hfr
    have hs : x64FunnelImmScr isRight pa pb (.imm cb) rd scr = scr := by
      delta x64FunnelImmScr; change (if cb.toNat % w.bits == 0 then _ else _) = _; rw [h0]; rfl
    rw [hs]
    exact scrOk_mono hscr fun r hr => hfr.1 r fun hm => hrd_sc (List.mem_singleton.mp hm ▸ hr)
  | false =>
    rw [h0, ite_eq_right Bool.false_ne_true] at hfr
    cases hdst : (if isRight then pb else pa) <;> cases hsrc : (if isRight then pa else pb)
    all_goals
      rw [hdst, hsrc] at hfr; dsimp only [funnelImmClobRegs] at hfr
      delta x64FunnelImmScr; change ScrOk _ _ (if cb.toNat % w.bits == 0 then _ else _) _
      rw [h0, ite_eq_right Bool.false_ne_true]; rw [hdst, hsrc]; dsimp only
    all_goals first
      | (intro _ hp; cases hp)
      | (split at hfr
         · rename_i h; simp only [h, ↓reduceIte]
           exact scrOk_mono hscr fun r hr => hfr.1 r fun hm =>
             hrd_sc (List.mem_singleton.mp hm ▸ hr)
         · rename_i h; simp only [h, Bool.false_eq_true, ↓reduceIte]
           refine scrOk_kill hscr fun r hr hnot => hfr.1 r fun hm => ?_
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
           rcases hm with rfl | rfl
           · exact hrd_sc hr
           · exact hnot List.mem_cons_self)
      | (refine scrOk_kill hscr fun r hr hnot => hfr.1 r fun hm => ?_
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
         rcases hm with rfl | rfl
         · exact hrd_sc hr
         · exact hnot List.mem_cons_self)

private theorem funnelClob_sub_dst {w : Width} {isRight : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {cb : BitVec w.bits} {rd : Reg64} :
    ∀ r ∈ (if cb.toNat % w.bits == 0 then [rd]
      else funnelImmClobRegs w (if isRight then pb else pa) (if isRight then pa else pb) rd),
      r ∈ [rd] ++ x64Scratch := by
  intro r hr
  by_cases h0 : cb.toNat % w.bits == 0
  · simp only [h0, ↓reduceIte, List.mem_singleton] at hr; subst hr; simp
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hr
    cases hdst : (if isRight then pb else pa) <;> cases hsrc : (if isRight then pa else pb)
    all_goals rw [hdst, hsrc] at hr; dsimp only [funnelImmClobRegs] at hr
    all_goals first
      | (simpa [List.singleton_append] using hr)
      | (split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false, x64Scratch,
          List.singleton_append] at hr ⊢ <;> rcases hr with rfl | rfl <;> simp)
      | (simp only [List.mem_cons, List.not_mem_nil, or_false, x64Scratch,
          List.singleton_append] at hr ⊢; rcases hr with rfl | rfl <;> simp)

private theorem opScr_funnel_imm_wp [Host] {E : Int64 → MachineData → Prop}
    {scr : List (Reg64 × BitVec 64)} (isRight : Bool) {w : Width} (hw' : w = .W32 ∨ w = .W64)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {cb : BitVec w.bits} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hw : opFunnelIns w isRight pa pb (.imm cb) rd = some (ci, clob))
    (hrd_sc : rd ∉ x64Scratch)
    (hargs2 : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (ha : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    let code : OpCode [.bits w.bits, .bits w.bits, .bits w.bits] [.bits w.bits] :=
      if isRight then .fshr w.bits else .fshl w.bits
    let want := if isRight then ((va ++ vb) >>> (cb.toNat % w.bits)).extractLsb' 0 w.bits
      else ((va ++ vb) <<< (cb.toNat % w.bits)).extractLsb' w.bits w.bits
    _root_.Program.wp (emitClean ci) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits w.bits) want ∧
      (x64Gpr.zeroExtOp code (pa, pb, .imm cb, ()) (.gpr rd, ()) = true →
        AbiGprHolds (x64Mach.getGpr s' rd) (.bits w.bits) want) ∧
      x64Mach.mem s' = x64Mach.mem s ∧
      x64Mach.Frame x64CondReads s s' ([rd] ++ x64Scratch) [] clob ∧
      ScrOk x64Mach x64Scratch (x64FunnelImmScr isRight pa pb (.imm cb) rd scr) s') E s := by
  intro code want
  let z32 : Bool := (w == .W32) && (cb.toNat % 32 != 0 ||
    match (if isRight then pb else pa) with | .imm _ => true | .gpr rs => rs != rd | _ => false)
  have hz_fn : z32 = true → w = .W32 ∧
      (cb.toNat % 32 ≠ 0 ∨ (if isRight then pb else pa) ≠ .gpr rd) := fun h1 => by
    obtain ⟨hw32b, hor⟩ := Bool.and_eq_true_iff.mp h1
    refine ⟨by cases w <;> simp at hw32b <;> rfl, ?_⟩
    rcases Bool.or_eq_true_iff.mp hor with hnz | hne
    · exact .inl (bne_iff_ne.mp hnz)
    · refine .inr fun heq => by rw [heq] at hne; simp at hne
  refine Program.wp.mono (opFunnel_imm_clob_wp z32 w hw' isRight hz_fn hw hrd_sc hargs2 ha hb) ?_
  rintro s' ⟨hhold, hzv, hm, hfr⟩
  refine ⟨hhold, fun hze => ?_, hm,
    hfr.weaken (fun r hr => funnelClob_sub_dst r hr) (fun _ hf => hf) (by simp),
    scrOk_funnel hscr hrd_sc hfr⟩
  have hw32 : w = .W32 := by
    cases hw' with
    | inl h32 => exact h32
    | inr h64 =>
      subst h64
      cases isRight <;> cases hze
  subst hw32
  have hz1 : z32 = true := by
    have ite_tf : ∀ b : Bool, (if b = true then true else false) = true → b = true := by
      intro b h; cases b <;> cases h <;> rfl
    cases isRight
    · cases pa <;> exact ite_tf z32 hze
    · cases pb <;> exact ite_tf z32 hze
  exact ⟨width_bits_le_64 .W32, hzv hz1 rfl⟩

private theorem opScr_funnel_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (isRight : Bool) (n : Nat) {sig rs : List Ty}
    (hsig : sig = [.bits n, .bits n, .bits n]) (hrs : rs = [.bits n])
    (letFun : OpCode [.bits n, .bits n, .bits n] [.bits n])
    (hfun : letFun = if isRight then .fshr n else .fshl n)
    {code : OpCode sig rs} (hcode : code = hsig ▸ hrs ▸ letFun)
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr code pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  subst hsig hrs hcode hfun
  rcases pas with ⟨pa, pb, pc, ⟨⟩⟩; rcases vs with ⟨va, vb, vc, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  obtain ⟨ha, hb, hc'⟩ := trel3 hvs
  have hm0 : (x64Op (if isRight then (.fshr n : OpCode _ _) else .fshl n)
      (pa, pb, pc, ()) (pd, ()) vh).map
      (fun (c0, cl0) => (c0, cl0, match pd with
        | .gpr rd => x64FunnelImmScr isRight pa pb pc rd scr
        | _ => [])) = some (c, clob, scrOut) := by
    cases isRight <;> cases pd <;> exact hc0
  rcases Option.map_eq_some_iff.mp hm0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
  rcases Prod.mk.inj hmk with ⟨rfl, hmk⟩; rcases Prod.mk.inj hmk with ⟨rfl, hscr_eq⟩
  cases pd with
  | vec _ =>
    cases isRight <;> (dsimp only [x64Op, emitCleanPair, Option.map, x64OpIns] at h0; cases h0)
  | gpr rd =>
    dsimp only at hscr_eq
    cases pc with
    | gpr _ | vec _ =>
      have hs0 : scrOut = [] := by cases isRight <;> exact hscr_eq.symm
      exact finishEmpty_scr hargs hdst hvs hwp (by cases isRight <;> rfl) h0 hs0
    | imm cb =>
      rcases hc' with rfl; subst hscr_eq
      dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0
      have hw0 : withWideWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
          PArg Reg64 RegMm CondCode (.bits k) × PArg Reg64 RegMm CondCode (.bits k))
          n (pa, pb, .imm cb) (fun w (p, q, r) => opFunnelIns w isRight p q r rd) =
          some (ci, cl0) := by
        cases isRight <;> exact hc
      refine withWideWidth_elim hw0 fun w hn hw => ?_; subst hn
      have hw' : w = .W32 ∨ w = .W64 := by
        cases isRight <;> cases w <;> first | exact .inl rfl | exact .inr rfl | cases hc
      have hwp0 : P ((if isRight then ((va ++ vb) >>> (cb.toNat % w.bits)).extractLsb' 0 w.bits
          else ((va ++ vb) <<< (cb.toNat % w.bits)).extractLsb' w.bits w.bits), ()) := by
        cases isRight <;> (dsimp only [OpCode.wp] at hwp ⊢; exact hwp)
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (opScr_funnel_imm_wp isRight hw' hw (dst_gpr_not_sc hdst)
          (fun r hr => arg3_not_sc hargs r (List.mem_append_left _ hr)) hscr ha hb) ?_
      rintro s' ⟨hhold, hab, hm, hfr, hsc'⟩
      exact ⟨⟨⟨(_, ()), hwp0, TRel.cons hhold .nil,
        fun {_} ht rd' hd' hze => by cases ht; cases hd'; exact hab hze,
        fun {_ _ _ _ _ _} _ h2 _ => by cases h2⟩, hm, hsc'⟩, hfr⟩

private theorem opScr_bswap_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {t : Ty} {sig rs : List Ty}
    (hsig : sig = [t]) (hrs : rs = [t]) {code : OpCode sig rs}
    (hcode : code = hsig ▸ hrs ▸ .bswap t)
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op code pas dsts vh).map (fun (c, cl) => (c, cl, scr)) = some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  subst hsig hrs hcode
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0
  cases t <;> try (dsimp only [x64OpIns] at hc; cases hc)
  cases pd with
  | vec _ => dsimp only [x64OpIns] at hc; cases hc
  | gpr rd =>
    dsimp only [x64OpIns] at hc; rename_i n
    dsimp only [OpCode.wp, lift1] at hwp
    exact finishRd_scr hscr (m := n) (hm := rfl) rfl rfl (dst_gpr_not_sc hdst) hwp
      (fun {_} _ => Program.wp.mono (opBswap_rd_wp (decide (n = 32)) n
        (fun h => of_decide_eq_true h) hc ha)
        fun s' ⟨hg, hzv, hm, hfr⟩ => ⟨hg, fun hze => by
          have hn32 : n = 32 := x64ZeroExtOp_bswap_eq hze
          exact hzv (by simp [hn32]) hn32, hm, hfr⟩) rfl

private def bitcntOpCode (bk : BitcntKind) (n : Nat) : OpCode [.bits n] [.bits n] :=
  match bk with | .clz => .clz n | .cls => .cls n | .ctz => .ctz n | .popcnt => .popcnt n

private theorem opScr_bitcnt_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (bk : BitcntKind) (n : Nat) {sig rs : List Ty}
    (hsig : sig = [.bits n]) (hrs : rs = [.bits n])
    {code : OpCode sig rs} (hcode : code = hsig ▸ hrs ▸ bitcntOpCode bk n)
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr code pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  subst hsig hrs hcode
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  have hm0 : (x64Op (bitcntOpCode bk n) (pa, ()) (pd, ()) vh).map
      (fun (c0, cl0) => (c0, cl0, if bk == .cls then x64ScrKill [.r11] scr else scr)) =
      some (c, clob, scrOut) := by
    cases bk <;> exact hc0
  rcases Option.map_eq_some_iff.mp hm0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, hscr_eq⟩
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0
  cases pd with
  | vec _ => cases bk <;> (dsimp only [bitcntOpCode, x64OpIns] at hc; cases hc)
  | gpr rd =>
    have hw0 : withWidth (F := PArg Reg64 RegMm CondCode ∘ Ty.bits) n pa
        (fun w p => opBitcntIns w bk p rd) = some (ci, cl0) := by
      cases bk <;> exact hc
    refine withWidth_elim hw0 fun w hn hw => ?_; subst hn
    have hwp0 : P (bk.eval w va, ()) := by
      cases bk <;> exact hwp
    exact finishBc_scr (code := bitcntOpCode bk w.bits) bk rfl rfl rfl rfl rfl rfl
      (dst_gpr_not_sc hdst) (fun r hr => hargs r (List.mem_append_left _ hr)) hscr ha hw hwp0
      hscr_eq fun hw32 => by
        cases bk
        · exact x64ZeroExtOp_bitcnt_false w .clz hw32 pa rd
        · exact x64ZeroExtOp_bitcnt_false w .cls hw32 pa rd
        · exact x64ZeroExtOp_bitcnt_false w .ctz hw32 pa rd
        · exact x64ZeroExtOp_bitcnt_false w .popcnt hw32 pa rd

private theorem opScr_ext_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (ek : Fin 3) (m n : Nat) {sig rs : List Ty}
    (hsig : sig = [.bits m]) (hrs : rs = [.bits n])
    {code : OpCode sig rs}
    (hcode : code = hsig ▸ hrs ▸ match ek with
      | ⟨0, _⟩ => .zext m n | ⟨1, _⟩ => .sext m n | ⟨2, _⟩ => .trunc m n)
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op code pas dsts vh).map (fun (c, cl) => (c, cl, scr)) = some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  subst hsig hrs hcode
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0
  match ek with
  | ⟨0, _⟩ =>
    cases pd with
    | vec _ => dsimp only [x64OpIns] at hc; cases hc
    | gpr rd =>
      dsimp only [x64OpIns] at hc
      exact finishRd_scr hscr (m := n) (hm := rfl) rfl rfl (dst_gpr_not_sc hdst) hwp
        (fun {_} _ => Program.wp.mono (opZext_zext_spec m n hc ha) fun s' ⟨hab, hm, hfr⟩ =>
          ⟨hab.toGprHolds, fun _ => hab.2, hm, hfr⟩) rfl
  | ⟨1, _⟩ =>
    cases pd with
    | vec _ => dsimp only [x64OpIns] at hc; cases hc
    | gpr rd =>
      dsimp only [x64OpIns] at hc
      let z32 := decide (n = 32 && (m == 8 || m == 16))
      have hz_fn : z32 = true → n = 32 ∧ (m = 8 ∨ m = 16) := fun hz1 => by
        simp only [z32, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz1
        exact hz1
      exact finishRd_scr hscr (m := n) (hm := rfl) rfl rfl (dst_gpr_not_sc hdst) hwp
        (fun {_} _ => Program.wp.mono (opSext_rd_wp z32 m n hz_fn hc ha) fun s' ⟨hg, hzv, hm,
          hfr⟩ =>
          ⟨hg, fun hze => by
            obtain ⟨hn32, hz1⟩ := x64ZeroExtOp_sext_eq hze
            exact hzv (by simpa [z32, hn32] using hz1) hn32, hm, hfr⟩) rfl
  | ⟨2, _⟩ =>
    cases pd with
    | vec _ => dsimp only [x64OpIns] at hc; cases hc
    | gpr rd =>
      dsimp only [x64OpIns] at hc
      let z32 := z32Trunc m n pa rd
      have hz_fn : z32 = true → n = 32 ∧ m = 64 ∧ pa ≠ .gpr rd := fun hz1 => by
        dsimp only [z32, z32Trunc] at hz1
        obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hz1
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
        exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, fun heq => by
          subst heq; cases rd <;> cases h3⟩
      exact finishRd_scr hscr (m := n) (hm := rfl) rfl rfl (dst_gpr_not_sc hdst) hwp
        (fun {_} _ => Program.wp.mono (opTrunc_rd_wp z32 m n hz_fn hc ha) fun s' ⟨hg, hzv, hm,
          hfr⟩ =>
          ⟨hg, fun hze => by
            obtain ⟨hn32, hz1⟩ := x64ZeroExtOp_trunc_eq hze
            exact hzv hz1 hn32, hm, hfr⟩) rfl

private def aluBinOpCode (ak : AluBinKind) (n : Nat) : OpCode [.bits n, .bits n] [.bits n] :=
  match ak with
  | .add => .add (.bits n) | .sub => .sub (.bits n) | .mul => .mul (.bits n)
  | .and => .and (.bits n) | .or => .or (.bits n) | .xor => .xor (.bits n)

private theorem opScr_bin_bits_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (ak : AluBinKind) (n : Nat)
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bits n, .bits n]} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
        opBinScrIns scr w ak p q rd vh).map (fun (ci, cl, s') => (emitClean ci, cl, s')) =
        some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs (R := Reg64) (V := RegMm) (C := CondCode) (ts := [.bits n])
      (.gpr rd, ()), r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) (pa, pb, ()) vs)
    (hwp : (aluBinOpCode ak n).wp vs P) :
    OpScrGoal h k (aluBinOpCode ak n) (pa, pb, ()) (.gpr rd, ()) vs P c clob scrOut s post := by
  rcases vs with ⟨va, vb, ⟨⟩⟩
  obtain ⟨ha, hb⟩ := trel2 hvs
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl', s''⟩, hw, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  have hwp' : P (ak.eval va vb, ()) := by
    cases ak <;> (
      dsimp only [aluBinOpCode, AluBinKind.eval, OpCode.wp, Ty.hasFloat, lift2] at hwp ⊢
      exact hwp)
  refine x64_fallsTo_of_wp fun {_} _ =>
    Program.wp.mono (x64Gpr_opScr_bin_wp hw hargs (dst_gpr_not_sc hdst) hscr ha hb) ?_
  rintro s' ⟨hg, hzv, hm, hfr, hsc'⟩
  exact ⟨⟨⟨(_, ()), hwp', TRel.cons hg .nil,
    (fun {_} ht rd' hd' hz => by
      cases ht; cases hd'
      by_cases h32 : n = 32
      · subst h32; exact ⟨by decide, hzv rfl⟩
      · exfalso
        have ite_tf : ∀ b : Bool, (if b = true then true else false) = true → b = true := by
          intro b hb; cases b <;> cases hb <;> rfl
        cases ak <;> (
          have hzu := ite_tf _ hz
          revert hzu
          delta x64ZeroUpper32Op; dsimp only
          cases instDecidableEqNat n 32 with
          | isTrue h => exact fun _ => h32 h
          | isFalse _ => intro hzu; cases hzu)),
    (fun {_ _ _ _ _ _} _ h2 _ => by cases h2)⟩, hm, hsc'⟩, hfr⟩

private theorem opScr_cmp_bits_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (co : CmpOp) (n : Nat) {m : Ty} (hm : m = .bool)
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode m}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bits n, .bits n]} {P : Tup Val [m] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
        opCmpScrIns scr w co p q (cast (congrArg (PDst Reg64 RegMm CondCode) hm) pd)).map
          (fun (ci, cl, s') => (emitClean ci, cl, s')) = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs (ts := [m]) (pd, ()), r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) (pa, pb, ()) vs)
    (hwp : (OpCode.cmp co (.bits n) m hm).wp vs P) :
    OpScrGoal h k (.cmp co (.bits n) m hm) (pa, pb, ()) (pd, ()) vs P c clob scrOut s post := by
  subst hm; rcases vs with ⟨va, vb, ⟨⟩⟩
  obtain ⟨ha, hb⟩ := trel2 hvs; dsimp only [OpCode.wp, Ty.hasFloat, liftCmp] at hwp
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl', s''⟩, hw, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  refine withWidth_elim hw fun w hn hw' => ?_; subst hn
  refine x64_fallsTo_of_wp fun {_} _ =>
    Program.wp.mono (opCmpScr_wp w co scr hw' (arg2_not_sc hargs)
      (by rw [tupDstGprs_one] at hdst; exact hdst) hscr ha hb) ?_
  rintro s' ⟨⟨hhold, hmem, hfr⟩, hsc', hcmp⟩
  exact ⟨⟨⟨(_, ()), hwp, TRel.cons hhold .nil,
    (fun {_} ht rd' hd' hz => by cases ht; cases hd'; cases hz),
    fun {co' _ _ _ _ _} h1 h2 he hpa' hpd' hlf => by
      cases h1; cases h2; cases hpa'; cases hpd'
      cases he; exact hcmp _ hlf⟩, hmem, hsc'⟩, hfr⟩

private theorem opScr_select_bits_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (n : Nat)
    {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bool, .bits n, .bits n]} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
        match pc with
        | .imm b => (opCopyBitsIns w (if b then p else q) rd).map fun (c, cl) => (c, cl, scr)
        | .flag cc => selectFlagSeqScrIns scr w cc p q rd
        | .gpr rc =>
          let fast? : Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
            match p, q with
            | .imm ca, .imm cb => (selectGprMaskIns w rc ca cb rd).map fun (c, cl) => (c, cl, scr)
            | _, _ => none
          match fast? with
          | some res => some res
          | none =>
            (selectFlagSeqScrIns scr w .nz p q rd).map fun (c, _, scr1) =>
              (x64InsI .W8 (.test (.reg (b8 rc)) (.reg (b8 rc))) :: c, maskAll, scr1)
        | .vec _ => none).map (fun (ci, cl, s') => (emitClean ci, cl, s')) =
        some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bool, .bits n, .bits n]) (pc, pa, pb, ()), r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs (R := Reg64) (V := RegMm) (C := CondCode) (ts := [.bits n])
      (.gpr rd, ()), r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) (pc, pa, pb, ()) vs)
    (hwp : (OpCode.select (.bits n)).wp vs P) :
    OpScrGoal h k (.select (.bits n)) (pc, pa, pb, ()) (.gpr rd, ()) vs P c clob scrOut s post := by
  rcases vs with ⟨vc, va, vb, ⟨⟩⟩
  obtain ⟨hc', ha, hb⟩ := trel3 hvs; dsimp only [OpCode.wp, Ty.hasFloat] at hwp
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl', s''⟩, hw, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  refine x64_fallsTo_of_wp fun {_} _ =>
    Program.wp.mono (x64Gpr_opScr_select_wp hw hargs (dst_gpr_not_sc hdst) hscr hc' ha hb) ?_
  rintro s' ⟨hhold, hab, hm, hfr, hsc'⟩
  exact ⟨⟨⟨(_, ()), hwp, TRel.cons hhold .nil,
    fun {_} ht rd' hd' hze => by cases ht; cases hd'; exact hab hze,
    fun {_ _ _ _ _ _} h1 _ _ => by cases h1⟩, hm, hsc'⟩, hfr⟩

private def shiftOpCode (sk : ShiftKind) (n : Nat) : OpCode [.bits n, .bits n] [.bits n] :=
  match sk with
  | .shl => .shl (.bits n) | .lshr => .lshr (.bits n) | .ashr => .ashr (.bits n)
  | .rotl => .rotl (.bits n) | .rotr => .rotr (.bits n)

private theorem opScr_shift_bits_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (sk : ShiftKind) (hsk : sk = .shl ∨ sk = .lshr ∨ sk = .ashr)
    (n : Nat) {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bits n, .bits n]} {P : Tup Val [.bits n] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
        opShiftScrIns scr w sk p q rd).map (fun (ci, cl, s') => (emitClean ci, cl, s')) =
        some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bits n, .bits n]) (pa, pb, ()), r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs (R := Reg64) (V := RegMm) (C := CondCode) (ts := [.bits n])
      (.gpr rd, ()), r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) (pa, pb, ()) vs)
    (hwp : (shiftOpCode sk n).wp vs P) :
    OpScrGoal h k (shiftOpCode sk n) (pa, pb, ()) (.gpr rd, ()) vs P c clob scrOut s post := by
  rcases vs with ⟨va, vb, ⟨⟩⟩
  obtain ⟨ha, hb⟩ := trel2 hvs
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl', s''⟩, hw, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  refine withWidth_elim hw fun w hn hw' => ?_; subst hn
  have hwp' : P (sk.eval va (vb.toNat % w.bits), ()) := by
    rcases hsk with rfl | rfl | rfl <;>
      (dsimp only [shiftOpCode, ShiftKind.eval, OpCode.wp, Ty.hasFloat, lift2] at hwp ⊢; exact hwp)
  have hrd_sc : rd ∉ x64Scratch := dst_gpr_not_sc hdst
  let z32 : Bool := z32Shift w pb
  refine x64_fallsTo_of_wp fun {_} _ =>
    Program.wp.mono (opShiftScr_wp z32 w sk scr (pa := pa) (pb := pb) hsk
      (fun hz1 => by
        obtain ⟨hw_dec, hm_dec⟩ := Bool.and_eq_true_iff.mp hz1
        refine ⟨by cases w <;> simp at hw_dec <;> rfl, ?_⟩
        cases pb with
        | imm cb => exact bne_iff_ne.mp hm_dec
        | gpr _ => trivial
        | vec _ => cases hm_dec)
      hw' hrd_sc (arg2_not_sc hargs) hscr ha hb) ?_
  rintro s' ⟨⟨⟨hhold, hm, hfr⟩, hzv⟩, hsc'⟩
  exact ⟨⟨⟨(_, ()), hwp', TRel.cons hhold .nil,
    fun {_} ht rd' hd' hze => by
      cases ht; cases hd'
      have hw32 : w = .W32 := by
        rcases hsk with rfl | rfl | rfl <;> (cases w <;> first | rfl | cases hze)
      subst hw32
      have ite_tf : ∀ b : Bool, (if b = true then true else false) = true → b = true := by
        intro b h; cases b <;> cases h <;> rfl
      have hz1 : z32 = true := by
        rcases hsk with rfl | rfl | rfl <;> (cases pb <;> exact ite_tf z32 hze)
      exact ⟨width_bits_le_64 .W32, hzv hz1 rfl⟩,
    fun {_ _ _ _ _ _ _} h2 _ => by cases h2⟩, hm, hsc'⟩, hfr⟩

private def boolBinOpCode (bk : Fin 3) : OpCode [.bool, .bool] [.bool] :=
  match bk with | ⟨0, _⟩ => .and .bool | ⟨1, _⟩ => .or .bool | ⟨2, _⟩ => .xor .bool

private def boolBinFn (bk : Fin 3) : Bool → Bool → Bool :=
  match bk with | ⟨0, _⟩ => (· && ·) | ⟨1, _⟩ => (· || ·) | ⟨2, _⟩ => xor

private theorem opScr_boolBin_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (bk : Fin 3)
    {pa pb : PArg Reg64 RegMm CondCode .bool} {dsts : Tup (PDst Reg64 RegMm CondCode) [.bool]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    {vs : Tup Val [.bool, .bool]} {P : Tup Val [.bool] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hk' : (∃ ra rb, pa = .gpr ra ∧ pb = .gpr rb) ∨ (∃ a b, pa = .imm a ∧ pb = .imm b))
    (h0 : x64Op (boolBinOpCode bk) (pa, pb, ()) dsts vh = some (c, clob))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) (pa, pb, ()) vs)
    (hwp : (boolBinOpCode bk).wp vs P) :
    OpScrGoal h k (boolBinOpCode bk) (pa, pb, ()) dsts vs P c clob scr s post := by
  rcases vs with ⟨va, vb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  obtain ⟨ha, hb⟩ := trel2 hvs
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0
  cases pd with
  | vec _ | flag _ =>
    match bk with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => dsimp only [boolBinOpCode, x64OpIns] at hc; cases hc
  | gpr rd =>
    have hrd_sc : rd ∉ x64Scratch := dst_gpr_not_sc hdst
    have hwp_b : P (boolBinFn bk va vb, ()) := by
      match bk with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        dsimp only [boolBinOpCode, boolBinFn, OpCode.wp, Ty.hasFloat, lift2] at hwp ⊢; exact hwp
    have hwp_rd : ∀ [Host] (E : Int64 → MachineData → Prop),
        _root_.Program.wp (emitClean ci) (fun s' =>
          GprHolds (s'.regs.get64 rd) .bool (boolBinFn bk va vb) ∧
          ((∀ a b, pa = .imm a → pb = .imm b → False) → False → True) ∧
          (x64HasAllImm (sig := [.bool, .bool]) (pa, pb, ()) = true →
            AbiGprHolds (s'.regs.get64 rd) .bool (boolBinFn bk va vb)) ∧
          s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := fun {_} _ => by
      match bk with
      | ⟨0, _⟩ =>
        dsimp only [boolBinOpCode, boolBinFn, x64OpIns] at hc ⊢
        exact opBoolBin_gprImm_rd_wp _ _ _ Bool.and_comm (fun d s0 st => fallsTo_and8 st d s0)
          (by decide) hk' hc ha hb
      | ⟨1, _⟩ =>
        dsimp only [boolBinOpCode, boolBinFn, x64OpIns] at hc ⊢
        exact opBoolBin_gprImm_rd_wp _ _ _ Bool.or_comm (fun d s0 st => fallsTo_or8 st d s0)
          (by decide) hk' hc ha hb
      | ⟨2, _⟩ =>
        dsimp only [boolBinOpCode, boolBinFn, x64OpIns] at hc ⊢
        exact opBoolBin_gprImm_rd_wp _ _ _ Bool.xor_comm (fun d s0 st => fallsTo_xor8 st d s0)
          (by decide) hk' hc ha hb
    refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (hwp_rd _) ?_
    rintro s' ⟨hhold, _, hab, hm, hfr⟩
    exact ⟨⟨⟨(_, ()), hwp_b, TRel.cons hhold .nil,
      fun {_} ht rd' hd' hz => by
        cases ht; cases hd'
        have haimm : x64HasAllImm (sig := [.bool, .bool]) (pa, pb, ()) = true := by
          match bk with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exact hz
        exact hab haimm,
      fun {_ _ _ _ _ _} h1 _ _ => by cases h1⟩, hm,
      scrOk_mono hscr fun r hr => hfr.1 r
        fun hm' => hrd_sc (by simp only [List.mem_singleton] at hm'; exact hm' ▸ hr)⟩,
      hfr.weaken (fun _ hr => List.mem_append_left _ hr) (fun _ hf => hf) (by simp)⟩

private theorem opCopyBits_finish_scr {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {w : Width}
    {code : OpCode [.bits w.bits] [.bits w.bits]}
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {ci : List Instr} {clob : FlagMask} {va : BitVec w.bits}
    {P : Tup Val [.bits w.bits] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hdst : ∀ r ∈ tupDstGprs (R := Reg64) (V := RegMm) (C := CondCode) (ts := [.bits w.bits])
      (.gpr rd, ()), r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (ha : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hw : opCopyBitsIns w pa rd = some (ci, clob))
    (hwp : P (va, ()))
    (hz_imp : x64Gpr.zeroExtOp code (pa, ()) (.gpr rd, ()) = true →
      w = .W32 ∧ z32CopyBits w pa rd = true) :
    OpScrGoal h k code (pa, ()) (.gpr rd, ()) (va, ()) P (emitClean ci) clob scr s post := by
  let z32 : Bool := z32CopyBits w pa rd
  have hne : z32 = true → w = .W32 ∧ pa ≠ .gpr rd := fun hz1 => by
    obtain ⟨hw', hm'⟩ := Bool.and_eq_true_iff.mp hz1
    exact ⟨(by cases w <;> first | rfl | cases hw'),
      (fun heq => by subst heq; cases rd <;> cases hm')⟩
  exact finishRd_scr hscr (m := w.bits) (hm := rfl) rfl rfl (dst_gpr_not_sc hdst) hwp
    (fun {_} _ => Program.wp.mono (opCopyBits_rd_wp z32 w hne hw ha) fun _ ⟨hg, hzv, hm, hfr⟩ =>
      ⟨hg, fun hze => let ⟨hw32, hz1⟩ := hz_imp hze; hzv hz1 hw32, hm, hfr⟩) rfl

private theorem opScr_copy_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (isDecl : Bool) (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op (if isDecl then (.declassify t : OpCode [t] [t]) else .copy t) pas dsts vh).map
      (fun (c, cl) => (c, cl, scr)) = some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs)
    (hwp : (if isDecl then (.declassify t : OpCode [t] [t]) else .copy t).wp vs P) :
    OpScrGoal h k (if isDecl then (.declassify t : OpCode [t] [t]) else .copy t)
      pas dsts vs P c clob scrOut s post := by
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0
  cases t with
  | float _ | pair _ _ => cases isDecl <;> (dsimp only [x64OpIns] at hc; cases hc)
  | bool =>
    cases pd with
    | vec _ | flag _ => cases isDecl <;> (delta x64OpIns opCopyBoolIns at hc; cases hc)
    | gpr rd =>
      have hc' : opCopyBoolIns pa (.gpr rd) = some (ci, cl0) := by cases isDecl <;> exact hc
      have hwp' : P (va, ()) := by cases isDecl <;> exact hwp
      refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (opCopyBool_rd_wp hc' ha) ?_
      rintro s' ⟨hhold, hab, hm, hfr⟩
      exact ⟨⟨⟨(_, ()), hwp', TRel.cons hhold .nil,
        fun {_} ht rd' hd' hz => by
          cases ht; cases hd'
          exact hab (by cases isDecl <;> exact hz),
        fun {_ _ _ _ _ _} h1 _ _ => by cases h1⟩, hm,
        scrOk_mono hscr fun r hr => hfr.1 r fun hm' => hdst r hm' hr⟩,
        hfr.weaken (fun _ hr => List.mem_append_left _ hr) (fun _ hf => hf) (by simp)⟩
  | bits n =>
    cases pd with
    | vec _ => cases isDecl <;> (dsimp only [x64OpIns] at hc; cases hc)
    | gpr rd =>
      have hw0 : withWidth (F := PArg Reg64 RegMm CondCode ∘ Ty.bits) n pa
          (fun w p => opCopyBitsIns w p rd) = some (ci, cl0) := by cases isDecl <;> exact hc
      refine withWidth_elim hw0 fun w hn hw => ?_; subst hn
      have hwp' : P (va, ()) := by
        cases isDecl <;> exact hwp
      exact opCopyBits_finish_scr hdst hscr ha hw hwp' fun hze => by
        have hw32 : w = .W32 := by cases isDecl <;> cases w <;> first | rfl | cases hze
        subst hw32; refine ⟨rfl, ?_⟩
        have ite_tf : ∀ b : Bool, (if b = true then true else false) = true → b = true :=
          fun b h => by cases b <;> cases h <;> rfl
        cases isDecl <;> (
          simp only [Bool.false_eq_true, ↓reduceIte] at hze
          dsimp only [x64Gpr] at hze; delta x64ZeroExtOp at hze; try dsimp only at hze
          have hze' := ite_tf _ hze
          first | rw [x64ZeroUpper32Op_copy] at hze' | rw [x64ZeroUpper32Op_declassify] at hze'
          dsimp only [z32CopyBits]
          rw [show (Width.W32 == .W32) = true from rfl, Bool.true_and]
          cases pa <;> exact hze')

private theorem opScr_bitcast_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (t1 t2 : Ty) (hb : t1.size = t2.size)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t1]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t2]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t1]} {P : Tup Val [t2] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op (.bitcast t1 t2 hb) pas dsts vh).map
      (fun (c, cl) => (c, cl, scr)) = some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs)
    (hwp : (OpCode.bitcast t1 t2 hb).wp vs P) :
    OpScrGoal h k (.bitcast t1 t2 hb) pas dsts vs P c clob scrOut s post := by
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0
  cases t1 <;> cases t2 <;> try (dsimp only [x64OpIns] at hc; cases hc)
  cases pd with
  | vec _ => dsimp only [x64OpIns] at hc; cases hc
  | gpr rd =>
    delta x64OpIns at hc; dsimp only at hc
    cases hnw : x64BitWidths.contains _ with
    | false => rw [hnw] at hc; cases hc
    | true =>
      simp only [hnw, ↓reduceIte] at hc
      dsimp only [Ty.size] at hb; subst hb
      refine withWidth_elim hc fun w hn hw => ?_; subst hn
      dsimp only [OpCode.wp, toBits, ofBits, BitVec.cast] at hwp
      exact opCopyBits_finish_scr hdst hscr ha hw hwp fun hze => by
        have hw32 : w = .W32 := by cases w <;> first | rfl | cases hze
        subst hw32; refine ⟨rfl, ?_⟩
        have hzu : x64ZeroUpper32Op (.bitcast (.bits 32) (.bits 32) rfl) (pa, ())
            (PDst.gpr rd, ()) = true := by
          dsimp only [x64Gpr] at hze; delta x64ZeroExtOp at hze; dsimp only at hze
          cases hx : x64ZeroUpper32Op (.bitcast (.bits 32) (.bits 32) rfl) (pa, ())
            (PDst.gpr rd, ()) <;> rw [hx] at hze <;> first | rfl | cases hze
        dsimp only [z32CopyBits]; rw [show (Width.W32 == .W32) = true from rfl, Bool.true_and]
        cases pa with
        | imm _ => rfl
        | gpr _ | vec _ => rw [x64ZeroUpper32Op_bits32] at hzu; exact hzu

private theorem opScr_neg_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : (x64Op (.neg t) pas dsts vh).map
      (fun (c, cl) => (c, cl, scr)) = some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs)
    (hwp : (OpCode.neg t).wp vs P) :
    OpScrGoal h k (.neg t) pas dsts vs P c clob scrOut s post := by
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0
  cases t <;> try (dsimp only [x64OpIns] at hc; cases hc)
  cases pd with
  | vec _ => dsimp only [x64OpIns] at hc; cases hc
  | gpr rd =>
    dsimp only [x64OpIns] at hc; refine withWidth_elim hc fun w hn hw => ?_; subst hn
    dsimp only [OpCode.wp, lift1] at hwp
    exact finishRd_scr hscr (m := w.bits) (hm := rfl) rfl rfl (dst_gpr_not_sc hdst) hwp
      (fun {_} _ => Program.wp.mono (opNeg_rd_wp (decide (w = .W32)) w hw ha) fun s' ⟨hg, hzv, hm,
        hfr⟩ =>
        ⟨hg, fun hze => by
          have hw32 : w = .W32 := by cases w <;> first | rfl | cases hze
          subst hw32; exact hzv rfl rfl, hm, hfr⟩) rfl

private theorem opScr_not_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    {vs : Tup Val [t]} {P : Tup Val [t] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (h0 : x64Op (.not t) pas dsts vh = some (c, clob))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs)
    (hwp : (OpCode.not t).wp vs P) :
    OpScrGoal h k (.not t) pas dsts vs P c clob scr s post := by
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
  have ha := trel1 hvs
  dsimp only [x64Op] at h0; obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp h0
  cases t with
  | float _ | pair _ _ => dsimp only [x64OpIns] at hc; cases hc
  | bool =>
    dsimp only [x64OpIns] at hc
    refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (opBoolNot_rd_wp hc ha) ?_
    rintro s' ⟨hhold, hab, hm, hfr⟩
    exact ⟨⟨⟨(_, ()), hwp, TRel.cons hhold .nil,
      fun {_} ht rd' hd' hz => by cases ht; cases hd'; exact hab rd' rfl hz,
      fun {_ _ _ _ _ _} h1 _ _ => by cases h1⟩, hm,
      scrOk_mono hscr fun r hr =>
        hfr.1 r fun hm' => hdst r (by rw [tupDstGprs_one]; exact hm') hr⟩,
      hfr.weaken (fun _ hr => List.mem_append_left _ (by rw [tupDstGprs_one]; exact hr))
        (fun _ hf => hf) (by simp)⟩
  | bits n =>
    cases pd with
    | vec _ => dsimp only [x64OpIns] at hc; cases hc
    | gpr rd =>
      dsimp only [x64OpIns] at hc; refine withWidth_elim hc fun w hn hw => ?_; subst hn
      dsimp only [OpCode.wp, Ty.hasFloat, lift1] at hwp
      exact finishRd_scr hscr (m := w.bits) (hm := rfl) rfl rfl (dst_gpr_not_sc hdst) hwp
        (fun {_} _ => Program.wp.mono (opNot_rd_wp (decide (w = .W32)) w hw ha) fun s' ⟨hg, hzv,
          hm, hfr⟩ =>
          ⟨hg, fun hze => by
            have hw32 : w = .W32 := by cases w <;> first | rfl | cases hze
            subst hw32; exact hzv rfl rfl, hm, hfr⟩) rfl

private theorem finishEmpty_map {h : x64Mach.Host} {k : Nat}
    {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P)
    (hf : isBitsCmp code = false)
    (hc0 : (x64Op code pas dsts vh).map
      (fun (c, cl) => (c, cl, ([] : List (Reg64 × BitVec 64)))) = some (c, clob, scrOut)) :
    OpScrGoal h k code pas dsts vs P c clob scrOut s post := by
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
  rcases Prod.mk.inj hmk with ⟨hc_eq, hmk⟩; rcases Prod.mk.inj hmk with ⟨hcl_eq, hscr_eq⟩
  subst hc_eq hcl_eq
  exact finishEmpty_scr hargs hdst hvs hwp hf h0 hscr_eq.symm

private theorem opScr_boolBin_scr_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (bk : Fin 3)
    {pa pb : PArg Reg64 RegMm CondCode .bool} {dsts : Tup (PDst Reg64 RegMm CondCode) [.bool]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bool, .bool]} {P : Tup Val [.bool] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (h0 : x64Op (boolBinOpCode bk) (pa, pb, ()) dsts vh = some (c, clob))
    (hscr_eq : (match pa, pb with | .gpr _, .gpr _ | .imm _, .imm _ => scr | _, _ => []) = scrOut)
    (hargs : ∀ r ∈ tupArgGprs (ts := [.bool, .bool]) (pa, pb, ()), r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) (pa, pb, ()) vs)
    (hwp : (boolBinOpCode bk).wp vs P) :
    OpScrGoal h k (boolBinOpCode bk) (pa, pb, ()) dsts vs P c clob scrOut s post := by
  have hf : isBitsCmp (boolBinOpCode bk) = false := by
    match bk with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  cases pa <;> cases pb <;> (
    dsimp only at hscr_eq
    first
    | (subst hscr_eq; exact opScr_boolBin_case bk (.inl ⟨_, _, rfl, rfl⟩) h0 hdst hscr hvs hwp)
    | (subst hscr_eq; exact opScr_boolBin_case bk (.inr ⟨_, _, rfl, rfl⟩) h0 hdst hscr hvs hwp)
    | exact finishEmpty_scr hargs hdst hvs hwp hf h0 hscr_eq.symm)

private def aluBinTyOpCode (ak : AluBinKind) (t : Ty) : OpCode [t, t] [t] :=
  match ak with
  | .add => .add t | .sub => .sub t | .mul => .mul t
  | .and => .and t | .or => .or t | .xor => .xor t

private theorem opScr_bin_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (ak : AluBinKind) (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr (aluBinTyOpCode ak t) pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (aluBinTyOpCode ak t).wp vs P) :
    OpScrGoal h k (aluBinTyOpCode ak t) pas dsts vs P c clob scrOut s post := by
  have hf : isBitsCmp (aluBinTyOpCode ak t) = false := by cases ak <;> rfl
  cases t with
  | bits n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd with
    | vec vd =>
      have hm : (x64Op (aluBinTyOpCode ak (.bits n)) (pa, pb, ()) (.vec vd, ()) vh).map
          (fun (c, cl) => (c, cl, ([] : List (Reg64 × BitVec 64)))) = some (c, clob, scrOut) := by
        cases ak <;> exact hc0
      exact finishEmpty_map hargs hdst hvs hwp hf hm
    | gpr rd =>
      have hm : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
          PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
          opBinScrIns scr w ak p q rd vh).map (fun (ci, cl, s') => (emitClean ci, cl, s')) =
          some (c, clob, scrOut) := by
        cases ak <;> exact hc0
      exact opScr_bin_bits_case ak n hm hargs hdst hscr hvs (by cases ak <;> exact hwp)
  | bool =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩
    cases ak with
    | add | sub | mul =>
      delta x64OpScr aluBinTyOpCode at hc0; dsimp only at hc0
      rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c0, cl0⟩, h0, _⟩
      dsimp only [x64Op, emitCleanPair, Option.map] at h0; cases h0
    | and | or | xor =>
      delta x64OpScr aluBinTyOpCode at hc0; dsimp only at hc0
      rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
      rcases Prod.mk.inj hmk with ⟨hc_eq, hmk⟩; rcases Prod.mk.inj hmk with ⟨hcl_eq, hscr_eq⟩
      dsimp only at hc_eq hcl_eq; subst hc_eq hcl_eq
      first
      | exact opScr_boolBin_scr_case ⟨0, by decide⟩ h0
          (by cases pa <;> cases pb <;> exact hscr_eq) hargs hdst hscr hvs hwp
      | exact opScr_boolBin_scr_case ⟨1, by decide⟩ h0
          (by cases pa <;> cases pb <;> exact hscr_eq) hargs hdst hscr hvs hwp
      | exact opScr_boolBin_scr_case ⟨2, by decide⟩ h0
          (by cases pa <;> cases pb <;> exact hscr_eq) hargs hdst hscr hvs hwp
  | float _ | pair _ _ =>
    have hm : (x64Op (aluBinTyOpCode ak _) pas dsts vh).map
        (fun (c, cl) => (c, cl, ([] : List (Reg64 × BitVec 64)))) = some (c, clob, scrOut) := by
      cases ak <;> exact hc0
    exact finishEmpty_map hargs hdst hvs hwp hf hm

private theorem opScr_cmp_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (co : CmpOp) (t m : Ty) (hm : m = t.mask)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [m]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t, t]} {P : Tup Val [m] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr (.cmp co t m hm) pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.cmp co t m hm).wp vs P) :
    OpScrGoal h k (.cmp co t m hm) pas dsts vs P c clob scrOut s post := by
  cases t with
  | bits n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    delta x64OpScr at hc0; dsimp only at hc0
    exact opScr_cmp_bits_case co n hm hc0 hargs hdst hscr hvs hwp
  | bool | float _ | pair _ _ =>
    delta x64OpScr at hc0; dsimp only at hc0
    exact finishEmpty_map hargs hdst hvs hwp (by subst hm; rfl) hc0

private theorem opScr_select_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [.bool, t, t]}
    {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bool, t, t]} {P : Tup Val [t] → Prop} {s : MachineData}
    {post : MachineState → Prop}
    (hc0 : x64OpScr scr (.select t) pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.select t).wp vs P) :
    OpScrGoal h k (.select t) pas dsts vs P c clob scrOut s post := by
  cases t with
  | bits n =>
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd with
    | vec _ =>
      delta x64OpScr at hc0; dsimp only at hc0
      exact finishEmpty_map hargs hdst hvs hwp rfl hc0
    | gpr rd =>
      delta x64OpScr at hc0; dsimp only at hc0
      exact opScr_select_bits_case n hc0 hargs hdst hscr hvs hwp
  | bool | float _ | pair _ _ =>
    delta x64OpScr at hc0; dsimp only at hc0
    exact finishEmpty_map hargs hdst hvs hwp rfl hc0

private def shiftTyOpCode (sk : ShiftKind) (t : Ty) : OpCode [t, t] [t] :=
  match sk with
  | .shl => .shl t | .lshr => .lshr t | .ashr => .ashr t
  | .rotl => .rotl t | .rotr => .rotr t

private theorem opScr_shift_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (sk : ShiftKind)
    (hsk : sk = .shl ∨ sk = .lshr ∨ sk = .ashr) (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t, t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t, t]} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr (shiftTyOpCode sk t) pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (shiftTyOpCode sk t).wp vs P) :
    OpScrGoal h k (shiftTyOpCode sk t) pas dsts vs P c clob scrOut s post := by
  have hf : isBitsCmp (shiftTyOpCode sk t) = false := by cases sk <;> rfl
  cases t with
  | bits n =>
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd with
    | vec vd =>
      have hm : (x64Op (shiftTyOpCode sk (.bits n)) (pa, pb, ()) (.vec vd, ()) vh).map
          (fun (c, cl) => (c, cl, ([] : List (Reg64 × BitVec 64)))) = some (c, clob, scrOut) := by
        rcases hsk with rfl | rfl | rfl <;> exact hc0
      exact finishEmpty_map hargs hdst hvs hwp hf hm
    | gpr rd =>
      have hm : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
          PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w (p, q) =>
          opShiftScrIns scr w sk p q rd).map (fun (ci, cl, s') => (emitClean ci, cl, s')) =
          some (c, clob, scrOut) := by
        rcases hsk with rfl | rfl | rfl <;> exact hc0
      exact opScr_shift_bits_case sk hsk n hm hargs hdst hscr hvs
        (by rcases hsk with rfl | rfl | rfl <;> exact hwp)
  | bool | float _ | pair _ _ =>
    have hm : (x64Op (shiftTyOpCode sk _) pas dsts vh).map
        (fun (c, cl) => (c, cl, ([] : List (Reg64 × BitVec 64)))) = some (c, clob, scrOut) := by
      rcases hsk with rfl | rfl | rfl <;> exact hc0
    exact finishEmpty_map hargs hdst hvs hwp hf hm

private theorem opScr_not_scr_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (t : Ty)
    {pas : Tup (PArg Reg64 RegMm CondCode) [t]} {dsts : Tup (PDst Reg64 RegMm CondCode) [t]}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [t]} {P : Tup Val [t] → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr (.not t) pas dsts vh = some (c, clob, scrOut))
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.not t).wp vs P) :
    OpScrGoal h k (.not t) pas dsts vs P c clob scrOut s post := by
  delta x64OpScr at hc0; dsimp only at hc0
  cases t with
  | float _ | pair _ _ =>
    rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c0, cl0⟩, h0, _⟩
    dsimp only [x64Op, emitCleanPair, Option.map, x64OpIns] at h0; cases h0
  | bool | bits _ =>
    rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c0, cl0⟩, h0, hmk⟩
    simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
    exact opScr_not_case _ h0 hdst hscr hvs hwp

public section

theorem x64Gpr_opScr_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val sig} {P : Tup Val rs → Prop} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpScr scr code pas dsts vh = some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (tupDstGprs dsts ++ x64Scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            x64Gpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (x64Mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            x64Gpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk x64Mach x64Gpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s') post := by
  have hc0' := hc0
  delta x64OpScr at hc0; dsimp only at hc0
  cases code
  all_goals first
    | exact finishEmpty_map hargs hdst hvs hwp rfl hc0
    | skip
  case add t => exact opScr_bin_case .add t hc0' hargs hdst hscr hvs hwp
  case sub t => exact opScr_bin_case .sub t hc0' hargs hdst hscr hvs hwp
  case mul t => exact opScr_bin_case .mul t hc0' hargs hdst hscr hvs hwp
  case and t => exact opScr_bin_case .and t hc0' hargs hdst hscr hvs hwp
  case or t => exact opScr_bin_case .or t hc0' hargs hdst hscr hvs hwp
  case xor t => exact opScr_bin_case .xor t hc0' hargs hdst hscr hvs hwp
  case cmp co t m hm => exact opScr_cmp_case co t m hm hc0' hargs hdst hscr hvs hwp
  case select t => exact opScr_select_case t hc0' hargs hdst hscr hvs hwp
  case shl t => exact opScr_shift_case .shl (.inl rfl) t hc0' hargs hdst hscr hvs hwp
  case lshr t => exact opScr_shift_case .lshr (.inr (.inl rfl)) t hc0' hargs hdst hscr hvs hwp
  case ashr t => exact opScr_shift_case .ashr (.inr (.inr rfl)) t hc0' hargs hdst hscr hvs hwp
  case copy t => exact opScr_copy_case false t hc0 hdst hscr hvs hwp
  case declassify t => exact opScr_copy_case true t hc0 hdst hscr hvs hwp
  case bitcast t1 t2 hb => exact opScr_bitcast_case t1 t2 hb hc0 hdst hscr hvs hwp
  case neg t => exact opScr_neg_case t hc0 hdst hscr hvs hwp
  case not t => exact opScr_not_scr_case t hc0' hdst hscr hvs hwp
  case zext m n => exact opScr_ext_case ⟨0, by decide⟩ m n rfl rfl rfl hc0 hdst hscr hvs hwp
  case sext m n => exact opScr_ext_case ⟨1, by decide⟩ m n rfl rfl rfl hc0 hdst hscr hvs hwp
  case trunc m n => exact opScr_ext_case ⟨2, by decide⟩ m n rfl rfl rfl hc0 hdst hscr hvs hwp
  case ofBool n => exact opScr_ofBool_case rfl rfl rfl hc0 hdst hscr hvs hwp
  case bswap t => exact opScr_bswap_case rfl rfl rfl hc0 hdst hscr hvs hwp
  case clz n => exact opScr_bitcnt_case .clz n rfl rfl rfl hc0' hargs hdst hscr hvs hwp
  case cls n => exact opScr_bitcnt_case .cls n rfl rfl rfl hc0' hargs hdst hscr hvs hwp
  case ctz n => exact opScr_bitcnt_case .ctz n rfl rfl rfl hc0' hargs hdst hscr hvs hwp
  case popcnt n => exact opScr_bitcnt_case .popcnt n rfl rfl rfl hc0' hargs hdst hscr hvs hwp
  case rotl t => exact opScr_rot_case false t rfl rfl (.rotl t) rfl rfl hc0' hargs hdst hscr hvs hwp
  case rotr t => exact opScr_rot_case true t rfl rfl (.rotr t) rfl rfl hc0' hargs hdst hscr hvs hwp
  case fshl n =>
    exact opScr_funnel_case false n rfl rfl (.fshl n) rfl rfl hc0' hargs hdst hscr hvs hwp
  case fshr n =>
    exact opScr_funnel_case true n rfl rfl (.fshr n) rfl rfl hc0' hargs hdst hscr hvs hwp

private theorem x64Gpr_opAddrScr_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {sa : Option (ScrAddr Reg64)} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {dsts : Tup (PDst Reg64 RegMm CondCode) rs} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {saOut : Option (ScrAddr Reg64)} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64OpAddrScr scr sa code pas dsts vh = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch)
    (hdst : ∀ r ∈ tupDstGprs dsts, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (_hsa : ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg? sa s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (tupDstGprs dsts ++ x64Scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') dsts rvs ∧
          (∀ {t0} {ht : rs = [t0]} {rd}, dsts = ht ▸ (.gpr rd, ()) →
            x64Gpr.zeroExtOp code pas dsts = true →
            AbiGprHolds (x64Mach.getGpr s' rd) t0 (ht ▸ rvs).1) ∧
          (∀ {co w pa pb pd lf} {h1 : sig = [.bits w, .bits w]} {h2 : rs = [.bool]}
              {_he : code = h1 ▸ h2 ▸ (.cmp co (.bits w) .bool rfl)},
            pas = h1 ▸ (pa, pb, ()) → dsts = h2 ▸ (pd, ()) →
            x64Gpr.cmpFlagsOut? co w pa pb pd = some lf →
            FlagCmpOk x64Mach x64Gpr s'
              (if lf then (h1 ▸ vs).1 else (h1 ▸ vs).2.1)
              (if lf then (h1 ▸ vs).2.1 else (h1 ▸ vs).1) false)) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s' ∧
        ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg? (killScrAddr (tupDstGprs dsts) saOut) s')
      post := by
  unfold x64OpAddrScr at hc0
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c', cl', s'⟩, h0, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl, rfl⟩
  exact fun hinf kont =>
    x64Gpr_opScr_spec h0 hargs hdst hscr hvs hwp hinf
      fun s'' ⟨h1, hm, hsc⟩ hfr => kont s'' ⟨h1, hm, hsc, trivial⟩ hfr

private theorem opAddrScr_aluZero_bin_case {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (ak : AluBinKind)
    (hnmul : ak ≠ .mul) {w : Nat}
    {pas : Tup (PArg Reg64 RegMm CondCode) [.bits w, .bits w]} {rd : Reg64}
    {eqNe : Bool} {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)} {vs : Tup Val [.bits w, .bits w]}
    {P : Tup Val [.bits w] → Prop} {s : MachineData} {post : MachineState → Prop}
    (heq : (match ak with | .add | .sub => true | _ => false) = eqNe)
    (hcl : clob ≠ FlagMask.none)
    (hc1 : (withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) w (pas.1, pas.2.1) fun w' (p, q) =>
        opBinScrIns scr w' ak p q rd vh).map (fun (ci, cl, s') => (emitClean ci, cl, s')) =
        some (c, clob, scrOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hrd_sc : rd ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (aluBinOpCode ak w).wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c
      ((PDst.gpr rd : PDst Reg64 RegMm CondCode (.bits w)).gprs ++ x64Scratch) [] clob s
      (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ x64Mach.PDstHolds s' (.bits w) (.gpr rd) rv ∧
          (∀ rd', w = 32 → (PDst.gpr rd : PDst Reg64 RegMm CondCode (.bits w)) = .gpr rd' →
            x64Gpr.zeroUpper32Op (aluBinOpCode ak w) pas (.gpr rd', ()) = true →
            x64Mach.getGpr s' rd' = rv.setWidth 64) ∧
          FlagCmpOk x64Mach x64Gpr s' rv 0#w eqNe) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s' ∧
        ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg?
          (killScrAddr (PDst.gpr rd : PDst Reg64 RegMm CondCode (.bits w)).gprs none) s')
      post := by
  rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases vs with ⟨va, vb, ⟨⟩⟩
  obtain ⟨ha, hb⟩ := trel2 hvs
  have hwp' : P (ak.eval va vb, ()) := by
    cases ak <;> (
      dsimp only [aluBinOpCode, AluBinKind.eval, OpCode.wp, Ty.hasFloat, lift2] at hwp ⊢
      exact hwp)
  rcases Option.map_eq_some_iff.mp hc1 with ⟨⟨ci, cl', s''⟩, h0, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  refine withWidth_elim h0 fun w' hn hw => ?_; subst hn
  have hwn : w'.bits = 8 ∨ w'.bits = 16 ∨ w'.bits = 32 ∨ w'.bits = 64 := by
    cases w' <;> simp [Width.bits]
  refine x64_fallsTo_of_wp fun {_} _ =>
    Program.wp.mono (opBinScr_wp (decide (w' = .W32)) w' ak scr
      (fun h => of_decide_eq_true h) hw hrd_sc (arg2_not_sc hargs) hscr ha hb) ?_
  rintro s' ⟨⟨hp, hflag⟩, hsc'⟩
  refine ⟨⟨⟨_, hwp', hp.1, fun rd' hn heq' _ => by
      cases heq'; cases w' <;> simp [Width.bits] at hn; exact hp.2.2.2 rfl rfl, ?_⟩,
    hp.2.1, hsc', trivial⟩, hp.2.2.1⟩
  have hf := hflag hcl
  cases ak with
  | mul => exact absurd rfl hnmul
  | add | sub => subst heq; exact x64FlagCmpOk_of_zf hf
  | and | or | xor =>
    subst heq; obtain ⟨_, hst⟩ := hf; exact x64FlagCmpOk_of_testFlags hwn hst

private theorem opAddrScr_aluZero_neg_case {h : x64Mach.Host} {k w : Nat}
    {scr : List (Reg64 × BitVec 64)} {pas : Tup (PArg Reg64 RegMm CondCode) [.bits w]}
    {rd : Reg64} {eqNe : Bool} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {vs : Tup Val [.bits w]} {P : Tup Val [.bits w] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (heq : true = eqNe) (hcl : clob ≠ FlagMask.none)
    (hc1 : (x64Op (.neg (.bits w)) pas (.gpr rd, ()) vh).map (fun (ci, cl') => (ci, cl', scr)) =
      some (c, clob, scrOut))
    (hrd_sc : rd ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : (OpCode.neg (.bits w)).wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c
      ((PDst.gpr rd : PDst Reg64 RegMm CondCode (.bits w)).gprs ++ x64Scratch) [] clob s
      (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ x64Mach.PDstHolds s' (.bits w) (.gpr rd) rv ∧
          (∀ rd', w = 32 → (PDst.gpr rd : PDst Reg64 RegMm CondCode (.bits w)) = .gpr rd' →
            x64Gpr.zeroUpper32Op (.neg (.bits w)) pas (.gpr rd', ()) = true →
            x64Mach.getGpr s' rd' = rv.setWidth 64) ∧
          FlagCmpOk x64Mach x64Gpr s' rv 0#w eqNe) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s' ∧
        ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg?
          (killScrAddr (PDst.gpr rd : PDst Reg64 RegMm CondCode (.bits w)).gprs none) s') post := by
  subst heq
  rcases pas with ⟨pa, ⟨⟩⟩; rcases vs with ⟨va, ⟨⟩⟩; have ha := trel1 hvs
  rcases Option.map_eq_some_iff.mp hc1 with ⟨⟨ci, cl'⟩, h0, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  dsimp only [x64Op] at h0; obtain ⟨ci0, h0', rfl⟩ := emitCleanPair_eq_some.mp h0
  dsimp only [x64OpIns] at h0'
  refine withWidth_elim h0' fun w' hn hw => ?_; subst hn
  dsimp only [OpCode.wp, Ty.hasFloat, lift1] at hwp
  cases pa with
  | vec _ => cases hw
  | imm _ => cases hw; exact absurd rfl hcl
  | gpr rs =>
    cases hw
    refine x64_fallsTo_of_wp fun {_} _ => ?_
    simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_optMovW w' s rd rs ha.2) ?_
    rintro s1 ⟨hrd1, hr1, hm1, hz1, _⟩
    refine x64_wp_step_last (fallsTo_negW_z w' s1 rd) ?_
    rintro _ ⟨rv, st, hrv, hrvz, hzf, rfl⟩
    exact ⟨⟨⟨-va, hwp, (GprHolds.bits_iff w' _ _).2 (by
      dsimp only [x64Mach, Machine.getGpr]; rw [Reg64s.get64_set64_same, hrv, hrd1]),
        fun rd' hn heq' _ => by
          cases heq'; cases w' <;> simp [Width.bits] at hn
          rw [Reg64s.get64_set64_same, hrvz rfl, hrd1],
        x64FlagCmpOk_of_zf (by rw [hrd1] at hzf; exact hzf)⟩,
      hm1, scrOk_mono hscr (fun r hr => by
        have hne : r ≠ rd := fun h => hrd_sc (h ▸ hr)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, hr1 r hne]), trivial⟩,
      x64_frame_of_eq (fun r hr => by
        change r ∉ rd :: x64Scratch at hr; simp only [List.mem_cons, not_or] at hr
        rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1), hr1 r hr.1])
        hz1 (updFlags_maskAll _ _)⟩

private theorem x64Gpr_opAddrScr_aluZero_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {sa : Option (ScrAddr Reg64)} {sig : List Ty} {w : Nat}
    {code : OpCode sig [.bits w]} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {pd : PDst Reg64 RegMm CondCode (.bits w)} {eqNe : Bool} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {saOut : Option (ScrAddr Reg64)} {vs : Tup Val sig} {P : Tup Val [.bits w] → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hfl : x64Gpr.aluZeroOut? w code pd = some eqNe)
    (hcl : clob ≠ FlagMask.none)
    (hc0 : x64OpAddrScr scr sa code pas (pd, ()) vh = some (c, clob, scrOut, saOut))
    (hargs : ∀ r ∈ tupArgGprs pas, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (_hsa : ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg? sa s)
    (hvs : TRel (x64Mach.PArgHolds s) pas vs) (hwp : code.wp vs P) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => (∃ rv : BitVec w, P (rv, ()) ∧ x64Mach.PDstHolds s' (.bits w) pd rv ∧
          (∀ rd, w = 32 → pd = .gpr rd →
            x64Gpr.zeroUpper32Op code pas (.gpr rd, ()) = true →
            x64Mach.getGpr s' rd = rv.setWidth 64) ∧
          FlagCmpOk x64Mach x64Gpr s' rv 0#w eqNe) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s' ∧
        ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s') post := by
  unfold x64OpAddrScr at hc0
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨c', cl', s'⟩, hc1, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl, rfl⟩
  dsimp only [x64Gpr] at hfl
  cases pd with
  | vec _ => exact none_ne_some (show x64AluZeroOut w code (.vec _) = none from rfl) hfl
  | gpr rd =>
    have hrd_sc : rd ∉ x64Scratch := hdst rd List.mem_cons_self
    cases code
    all_goals first
      | exact none_ne_some (show x64AluZeroOut w _ (.gpr rd) = none from rfl) hfl
      | skip
    case vmovemask t =>
      cases t <;> exact none_ne_some (show x64AluZeroOut _ _ (.gpr rd) = none from rfl) hfl
    case add =>
      delta x64OpScr at hc1; dsimp only at hc1
      exact opAddrScr_aluZero_bin_case .add (by decide) (Option.some.inj hfl) hcl hc1 hargs hrd_sc
        hscr hvs hwp
    case sub =>
      delta x64OpScr at hc1; dsimp only at hc1
      exact opAddrScr_aluZero_bin_case .sub (by decide) (Option.some.inj hfl) hcl hc1 hargs hrd_sc
        hscr hvs hwp
    case neg =>
      delta x64OpScr at hc1; dsimp only at hc1
      exact opAddrScr_aluZero_neg_case (Option.some.inj hfl) hcl hc1 hrd_sc hscr hvs hwp
    case and =>
      delta x64OpScr at hc1; dsimp only at hc1
      exact opAddrScr_aluZero_bin_case .and (by decide) (Option.some.inj hfl) hcl hc1 hargs hrd_sc
        hscr hvs hwp
    case or =>
      delta x64OpScr at hc1; dsimp only at hc1
      exact opAddrScr_aluZero_bin_case .or (by decide) (Option.some.inj hfl) hcl hc1 hargs hrd_sc
        hscr hvs hwp
    case xor =>
      delta x64OpScr at hc1; dsimp only at hc1
      exact opAddrScr_aluZero_bin_case .xor (by decide) (Option.some.inj hfl) hcl hc1 hargs hrd_sc
        hscr hvs hwp

theorem x64Gpr_storeScr_noLab {scr : List (Reg64 × BitVec 64)} {t : Ty}
    {pa : PArg Reg64 RegMm CondCode t} {a : AddrArg Reg64} {c : List Directive}
    {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    (h : x64StoreScr scr t pa a = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  intro l
  have hfb : ∀ {scr1 : List (Reg64 × BitVec 64)},
      ((x64StoreIns t pa a).map fun (ci, cl) => (emitClean ci, cl, scr1)) = some (c, clob, scrOut) →
      Kraken.Directive.label l ∉ c := by
    intro scr1 hm
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci, cl⟩, _, hmk⟩
    rcases Prod.mk.inj hmk with ⟨hc_eq, _⟩; subst hc_eq
    exact emitClean_noLab ci l
  delta x64StoreScr at h
  cases hv : x64AddrValid a with
  | false => rw [hv] at h; cases h
  | true =>
    rw [hv, Bool.not_true, ite_eq_right Bool.false_ne_true] at h
    cases t with
    | bool =>
      cases pa with
      | flag cc => dsimp only at h; cases h; exact emitClean_noLab _ l
      | imm _ | gpr _ | vec _ => exact hfb h
    | bits n =>
      by_cases h64 : n = 64
      · subst h64
        cases pa with
        | imm cv =>
          change (if fitsImm32 cv = true then _ else _) = _ at h
          cases hfit : fitsImm32 cv with
          | true => rw [hfit] at h; cases h; exact emitClean_noLab _ l
          | false => rw [hfit] at h; cases h; exact emitClean_noLab _ l
        | gpr _ | vec _ => exact hfb h
      · delta x64StoreScr.match_3 x64StoreScr._sparseCasesOn_3 at h
        dsimp only at h
        rw [dif_neg_p h64] at h
        exact hfb h
    | float _ | pair _ _ => exact hfb h

theorem x64Gpr_loadScr_noLab {scr : List (Reg64 × BitVec 64)} {t : Ty} {rd : Reg64}
    {a : AddrArg Reg64} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)}
    (h : x64LoadScr scr t rd a = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  unfold x64LoadScr at h; nolab_auto h

private theorem noLab_of_map_emitClean {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)}
    {opt : Option (List Instr × FlagMask × List (Reg64 × BitVec 64))}
    (hm : (opt.map fun (ci, cl, s') => (emitClean ci, cl, s')) = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := fun l => by
  rcases Option.map_eq_some_iff.mp hm with ⟨⟨ci, _, _⟩, _, hmk⟩
  rcases Prod.mk.inj hmk with ⟨rfl, _⟩; exact emitClean_noLab ci l

private theorem noLab_of_map_x64Op {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {f : List Directive × FlagMask → List Directive × FlagMask × List (Reg64 × BitVec 64)}
    (hf : ∀ p, (f p).1 = p.1)
    (hm : (x64Op code pas dsts vh).map f = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  rcases Option.map_eq_some_iff.mp hm with ⟨⟨c0, cl0⟩, h0, hmk⟩
  have hc_eq : c0 = c := (hf (c0, cl0)).symm.trans (Prod.mk.inj hmk).1
  subst hc_eq; exact emitCleanPair_noLab h0

theorem x64Gpr_opScr_noLab {scr : List (Reg64 × BitVec 64)} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {dsts : Tup (PDst Reg64 RegMm CondCode) rs} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    (h : x64OpScr scr code pas dsts vh = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  delta x64OpScr at h; dsimp only at h
  cases code
  all_goals first
    | exact noLab_of_map_x64Op (fun _ => rfl) h
    | skip
  case add t | sub t | mul t | and t | or t | xor t | shl t | lshr t | ashr t =>
    cases t
    case bits _ =>
      rcases pas with ⟨_, _, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
      cases pd with
      | gpr _ => exact noLab_of_map_emitClean h
      | vec _ => exact noLab_of_map_x64Op (fun _ => rfl) h
    all_goals exact noLab_of_map_x64Op (fun _ => rfl) h
  case cmp _ t _ _ =>
    cases t
    case bits _ =>
      rcases pas with ⟨_, _, ⟨⟩⟩; rcases dsts with ⟨_, ⟨⟩⟩; exact noLab_of_map_emitClean h
    all_goals exact noLab_of_map_x64Op (fun _ => rfl) h
  case select t =>
    cases t
    case bits _ =>
      rcases pas with ⟨_, _, _, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
      cases pd with
      | gpr _ => exact noLab_of_map_emitClean h
      | vec _ => exact noLab_of_map_x64Op (fun _ => rfl) h
    all_goals exact noLab_of_map_x64Op (fun _ => rfl) h

theorem x64Gpr_opAddrScr_noLab {scr : List (Reg64 × BitVec 64)} {sa : Option (ScrAddr Reg64)}
    {sig rs : List Ty} {code : OpCode sig rs} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {dsts : Tup (PDst Reg64 RegMm CondCode) rs} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {saOut : Option (ScrAddr Reg64)}
    (h : x64OpAddrScr scr sa code pas dsts vh = some (c, clob, scrOut, saOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  unfold x64OpAddrScr at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact x64Gpr_opScr_noLab h1

theorem x64Gpr_cmpMemAddrScr_noLab {scr : List (Reg64 × BitVec 64)} {sa : Option (ScrAddr Reg64)}
    {co : CmpOp} {n : Nat} {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)} {saOut : Option (ScrAddr Reg64)}
    (h : x64CmpMemAddrScr scr sa co n a pb pd = some (c, clob, scrOut, saOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  unfold x64CmpMemAddrScr at h; nolab_auto h

theorem x64Gpr_testOpScr_noLab {scr : List (Reg64 × BitVec 64)} {n : Nat} {neg : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    (h : x64TestOpScr scr n neg pa pb pd = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  unfold x64TestOpScr at h; nolab_auto h

theorem x64Gpr_testMemScr_noLab {scr : List (Reg64 × BitVec 64)} {n : Nat} {neg : Bool}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)}
    (h : x64TestMemScr scr n neg a pb pd = some (c, clob, scrOut)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  unfold x64TestMemScr at h; nolab_auto h

private theorem x64Gpr_testMemZextIdx_core {h : x64Mach.Host} {k n : Nat} {neg : Bool}
    {rb ri : Reg64} {sc : AddrScale} {disp : Int64}
    {pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {va : BitVec n} {vb : BitVec 64} {vi : BitVec 32}
    {vb_arg : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64TestMemZextIdx n neg rb ri sc disp pb pd = some (c, clob))
    (hrb : rb ∉ x64Scratch) (_hri : ri ∉ x64Scratch)
    (hpb_ns : ∀ r ∈ pb.gprs, r ∉ x64Scratch) (_hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hvb : GprHolds (x64Mach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (x64Mach.getGpr s ri) (.bits 32) vi)
    (hlv : loadVal (x64Mach.mem s) (.bits n)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb_arg) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#n
        x64Mach.PDstHolds s' .bool pd res ∧
        (if neg then CondCode.nz else CondCode.z).interp s'.status = res ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64TestMemZextIdx] at hc0
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hc0
  dsimp only [x64TestMemZextIdxIns] at hci
  by_cases hfit : fitsImm32 disp.toBitVec = true
  · simp only [hfit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hci
    rcases Option.map_eq_some_iff.mp hci with ⟨⟨ins, clob'⟩, hins, hmk⟩
    simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl⟩
    refine x64_fallsTo_of_wp fun {_} _ => ?_
    simp only [emitClean_cons]
    refine x64_wp_step_dir (fallsTo_movlD s .r10 ri) ?_
    rintro _ rfl
    let s1' : MachineData :=
      { s with regs := s.regs.set64 .r10 (((s.regs.get64 ri).setWidth 32).setWidth 64) }
    have hr10_ne_rb : .r10 ≠ rb := fun he => hrb (he ▸ by simp [x64Scratch])
    have hs1_rb : s1'.regs.get64 rb = vb := by
      dsimp only [x64Mach, Machine.getGpr, GprHolds] at hvb
      rw [BitVec.setWidth_eq] at hvb
      dsimp only [s1']; rw [Reg64s.get64_set64_of_ne _ .r10 rb _ hr10_ne_rb, hvb.2]
    have hs1_r10 : s1'.regs.get64 .r10 = vi.setWidth 64 := by
      have hvi' : (s.regs.get64 ri).setWidth 32 = vi := (GprHolds.bits_iff .W32 _ _).1 hvi
      dsimp only [s1']; rw [Reg64s.get64_set64_same, hvi']
    have hlv1 : loadVal (x64Mach.mem s1') (.bits n)
        ((AddrArg.baseIdxDisp rb .r10 sc disp).eval (x64Mach.getGpr s1')) = some va := by
      dsimp only [AddrArg.eval, x64Mach, Machine.getGpr]
      rwa [hs1_rb, hs1_r10]
    have hpb1 : x64Mach.PArgHolds s1' (.bits n) pb vb_arg := by
      cases pb with
      | gpr r =>
        have hr10_ne : .r10 ≠ r := fun he =>
          hpb_ns r List.mem_cons_self (he ▸ by simp [x64Scratch])
        dsimp only [s1', Machine.PArgHolds, x64Mach, Machine.getGpr] at hpb ⊢
        rwa [Reg64s.get64_set64_of_ne _ .r10 r _ hr10_ne]
      | imm _ | vec _ => exact hpb
    refine Program.wp.mono
      (wp_x64TestMemIns hins (Or.inr ⟨rb, sc, disp, rfl, hfit, hrb⟩) hpb_ns hlv1 hpb1) ?_
    rintro s2 ⟨hres, hfr⟩
    refine ⟨hres, fun r hr => ?_, hfr.2.1, hfr.2.2⟩
    have hr10_ne : .r10 ≠ r := fun he => hr (List.mem_append_right _ (he ▸ by simp [x64Scratch]))
    exact (hfr.1 r hr).trans (Reg64s.get64_set64_of_ne _ .r10 r _ hr10_ne)
  · simp [hfit] at hci

private theorem x64Gpr_testMemZextIdx_spec
    {fn : (w : Nat) → Bool → Reg64 → Reg64 → AddrScale → Int64 →
      PArg Reg64 RegMm CondCode (.bits w) → PDst Reg64 RegMm CondCode .bool →
      Option (List Directive × FlagMask)}
    {h : x64Mach.Host} {k n : Nat} {neg : Bool} {rb ri : Reg64} {sc : AddrScale} {disp : Int64}
    {pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {va : BitVec n} {vb : BitVec 64} {vi : BitVec 32}
    {vb_arg : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hfn : x64Gpr.testMemZextIdx? = some fn)
    (hc0 : fn n neg rb ri sc disp pb pd = some (c, clob))
    (hrb : rb ∉ x64Scratch) (hri : ri ∉ x64Scratch)
    (hpb_ns : ∀ r ∈ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hvb : GprHolds (x64Mach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (x64Mach.getGpr s ri) (.bits 32) vi)
    (hlv : loadVal (x64Mach.mem s) (.bits n)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb_arg) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => x64Mach.PDstHolds s' .bool pd
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#n) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  cases hfn
  exact fun hinf kont =>
    x64Gpr_testMemZextIdx_core hc0 hrb hri hpb_ns hdst hvb hvi hlv hpb hinf
      fun s' ⟨h1, _, h3⟩ hfr => kont s' ⟨h1, h3⟩ hfr

private theorem x64Gpr_testMemZextIdx_boolFlag_spec (_ : x64Gpr.hasTestFlags = true)
    {fn : (w : Nat) → Bool → Reg64 → Reg64 → AddrScale → Int64 →
      PArg Reg64 RegMm CondCode (.bits w) → PDst Reg64 RegMm CondCode .bool →
      Option (List Directive × FlagMask)}
    {h : x64Mach.Host} {k n : Nat} {neg : Bool} {rb ri : Reg64} {sc : AddrScale} {disp : Int64}
    {pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {va : BitVec n} {vb : BitVec 64} {vi : BitVec 32}
    {vb_arg : BitVec n} {cc : CondCode} {s : MachineData} {post : MachineState → Prop}
    (hfn : x64Gpr.testMemZextIdx? = some fn)
    (_hcl : clob ≠ FlagMask.none)
    (hcc : x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc)
    (hc0 : fn n neg rb ri sc disp pb pd = some (c, clob))
    (hrb : rb ∉ x64Scratch) (hri : ri ∉ x64Scratch)
    (hpb_ns : ∀ r ∈ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hvb : GprHolds (x64Mach.getGpr s rb) (.bits 64) vb)
    (hvi : GprHolds (x64Mach.getGpr s ri) (.bits 32) vi)
    (hlv : loadVal (x64Mach.mem s) (.bits n)
      (vb + (vi.setWidth 64 <<< sc.shift) + disp.toBitVec) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb_arg) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb_arg) 0#n
        x64Mach.PDstHolds s' .bool pd res ∧ x64Mach.evalCond s' cc = res ∧
          x64Mach.mem s' = x64Mach.mem s) post := by
  cases hfn
  have hcc_eq : cc = if neg then CondCode.nz else CondCode.z := by
    cases neg <;> (
      dsimp only [x64Gpr, Function.comp_apply] at hcc; exact (Option.some.inj hcc).symm)
  subst hcc_eq
  exact x64Gpr_testMemZextIdx_core hc0 hrb hri hpb_ns hdst hvb hvi hlv hpb

/-- Assembled `GprTarget` proof package for `x64Gpr` over `x64Mach` and `x64Scratch`. -/
theorem x64GprSpec : GprTarget x64Mach x64Gpr x64Scratch where
  negCond_reads := x64Gpr_negCond_reads; negCond_eval := x64Gpr_negCond_eval
  clearFlags_spec := x64Gpr_clearFlags_spec; mov_spec := x64Gpr_mov_spec
  movi_spec := x64Gpr_movi_spec
  setcc_spec := x64Gpr_setcc_spec; jmp_spec := x64Gpr_jmp_spec; jcc_spec := x64Gpr_jcc_spec
  jnzGpr_spec := x64Gpr_jnzGpr_spec; op_spec := x64Gpr_op_spec
  load_spec := x64Gpr_load_spec; store_spec := x64Gpr_store_spec
  load_zero32 := fun h0 {_ _ _ _ _ _ s post v} hc hrd ha hlv =>
    x64Gpr_load_zero32 h0 (s := s) (post := post) (v := v) hc hrd ha hlv
  load_zext := fun _ {_ _ _ _ _ _ _ v s post} hc hrd ha hlv =>
    x64Gpr_load_zext (v := v) (s := s) (post := post) hc hrd ha hlv
  op_zero32 := x64Gpr_op_zero32
  testOp_spec := x64Gpr_testOp_spec
  testJcc_spec := x64Gpr_testJcc_spec
  cmpMem_spec := x64Gpr_cmpMem_spec
  testMem_spec := x64Gpr_testMem_spec
  loadSext_spec := x64Gpr_loadSext_spec
  aluMem_spec := x64Gpr_aluMem_spec
  aluMem_zero32 := x64Gpr_aluMem_zero32
  jnzMem_spec := x64Gpr_jnzMem_spec
  rmwMem_spec := x64Gpr_rmwMem_spec
  leaArith_spec := x64Gpr_leaArith_spec
  leaArith_zero32 := x64Gpr_leaArith_zero32
  jnzGprInv_spec := fun hfn => x64Gpr_jnzGprInv_spec hfn
  op_boolFlag_spec := x64Gpr_op_boolFlag_spec
  op_cmpFlags_spec := x64Gpr_op_cmpFlags_spec
  op_aluZero_spec := x64Gpr_op_aluZero_spec
  testOp_boolFlag_spec := x64Gpr_testOp_boolFlag_spec
  testMem_boolFlag_spec := x64Gpr_testMem_boolFlag_spec
  cmpMem_flags_spec := x64Gpr_cmpMem_flags_spec
  moviDeadFlags?_spec := fun hfn => by cases hfn; exact x64Gpr_moviDeadFlags_spec
  op_zext := x64Gpr_op_zext
  storeScr_spec := fun hfn => by cases hfn; exact x64Gpr_storeScr_spec
  loadScr_spec := fun hfn => by cases hfn; exact x64Gpr_loadScr_spec
  opScr_spec := fun hfn => by cases hfn; exact x64Gpr_opScr_spec

/-- Assembled `GprTargetExt` proof package for `x64Gpr` over `x64Mach` and `x64Scratch`. -/
theorem x64GprSpecExt : GprTargetExt x64Mach x64Gpr x64Scratch where
  opAddrScr_spec := fun hfn => by cases hfn; exact x64Gpr_opAddrScr_spec
  opAddrScr_aluZero_spec := fun hfn => by cases hfn; exact x64Gpr_opAddrScr_aluZero_spec
  cmpMemAddrScr_spec := fun hfn => by cases hfn; exact x64Gpr_cmpMemAddrScr_spec
  testMemZextIdx_spec := x64Gpr_testMemZextIdx_spec
  testMemZextIdx_boolFlag_spec := x64Gpr_testMemZextIdx_boolFlag_spec
  testOpScr_spec := fun hfn => by cases hfn; exact x64Gpr_testOpScr_spec
  testMemScr_spec := fun hfn => by cases hfn; exact x64Gpr_testMemScr_spec

end

end LeanQbe.T.Amd64
