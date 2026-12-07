module

public import LeanQbe.T.Amd64.IselLemmas2
public import LeanQbe.T.Amd64.IselLemmasMask
import LeanQbe.T.Logic.MemLemmas

/-!
# x64 Scalar `GprTarget` Proofs — Part 3

Completes `opCmp`, `opSelect`, `opShift`, and `opFunnel` correctness
(`opDiv`/`opAddc`/`opSubb`/`opMulw`, `supportsScalarOp` 1-for-1, and `x64GprSpec`
continue in `IselLemmas4` and `IselLemmas5`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T

/-! ## 1. `opCmp_spec`, `testOp_spec`, `cmpMem_spec`, and `testMem_spec` -/

private theorem wp_cmpRegImm [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (rx : Reg64) (cy va : BitVec w.bits) (s : MachineData)
    (hrx_sc : rx ∉ x64Scratch) (hrx : (s.regs.get64 rx).setWidth w.bits = va) :
    _root_.Program.wp (emitClean (cmpRegImmIns w rx cy)) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      ∀ cc : CondCode, cc.interp s'.status = cc.interp (subFlags va cy)) E s := by
  unfold cmpRegImmIns
  split
  · rename_i h0
    have hcy : cy = 0#w.bits := beq_iff_eq.mp h0; subst hcy
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w s rx rx)) ?_
    rintro s' ⟨af, rfl⟩
    exact ⟨fun _ _ => rfl, rfl, rfl, fun cc => by rw [hrx]; exact cond_testFlags_self va af cc⟩
  · split
    · simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_imm w s rx cy)) ?_
      rintro s' rfl; exact ⟨fun _ _ => rfl, rfl, rfl, fun _ => by rw [hrx]⟩
    · simp only [emitClean_cons, emitClean_nil]
      have hrx10 := (ne_of_not_mem_x64Scratch hrx_sc).1
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r10 (cy.setWidth 64))) ?_
      rintro s1 rfl
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w _ rx .r10)) ?_
      rintro s2 rfl
      refine ⟨fun r hr => Reg64s.get64_set64_of_ne _ .r10 r _
        (ne_of_not_mem_x64Scratch hr).1.symm, rfl, rfl, fun _ => ?_⟩
      rw [Reg64s.get64_set64_of_ne _ .r10 rx _ hrx10.symm, hrx,
        Reg64s.get64_set64_same, setWidth_64_setWidth]

private theorem wp_cmpDirect [Host] {E : Int64 → MachineData → Prop} (w : Width)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {c : List Instr}
    {va vb : BitVec w.bits} {s : MachineData}
    (hc : cmpDirectIns w pa pb = some c)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      ∀ cc : CondCode, cc.interp s'.status = cc.interp (subFlags va vb)) E s := by
  cases pa <;> cases pb <;> simp only [cmpDirectIns] at hc <;> try contradiction
  · rename_i rx ry; simp only [Option.some.injEq] at hc; subst hc
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s rx ry)) ?_
    rintro s' rfl; exact ⟨fun _ _ => rfl, rfl, rfl, fun _ => by rw [hpa.2, hpb.2]⟩
  · rename_i rx cy; rcases hpb with rfl; simp only [Option.some.injEq] at hc; subst hc
    exact wp_cmpRegImm w rx cy va s (hargs rx (by simp [PArg.gprs])) hpa.2
  · rename_i cx ry; rcases hpa with rfl; simp only [Option.some.injEq] at hc; subst hc
    simp only [emitClean_cons, emitClean_nil]
    have hry := (ne_of_not_mem_x64Scratch (hargs ry (by simp [PArg.gprs]))).1
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r10 (cx.setWidth 64))) ?_
    rintro s1 rfl
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w _ .r10 ry)) ?_
    rintro s2 rfl
    refine ⟨fun r hr => Reg64s.get64_set64_of_ne _ .r10 r _
      (ne_of_not_mem_x64Scratch hr).1.symm, rfl, rfl, fun _ => ?_⟩
    rw [Reg64s.get64_set64_of_ne _ .r10 ry _ hry.symm, hpb.2,
      Reg64s.get64_set64_same, setWidth_64_setWidth]
  · rename_i cx cy; rcases hpa with rfl; rcases hpb with rfl
    simp only [Option.some.injEq] at hc; subst hc
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r11 (cx.setWidth 64))) ?_
    rintro s1 rfl
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD _ .r10 (cy.setWidth 64))) ?_
    rintro s2 rfl
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w _ .r11 .r10)) ?_
    rintro s3 rfl
    refine ⟨fun r hr => ?_, rfl, rfl, fun _ => ?_⟩
    · have hne := ne_of_not_mem_x64Scratch hr
      rw [Reg64s.get64_set64_of_ne _ .r10 r _ hne.1.symm,
        Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm]
    · rw [Reg64s.get64_set64_of_ne _ .r10 .r11 _ (by decide), Reg64s.get64_set64_same,
        Reg64s.get64_set64_same, setWidth_64_setWidth, setWidth_64_setWidth]

private theorem width_mem_x64BitWidths (w : Width) : x64BitWidths.contains w.bits = true := by
  cases w <;> decide

private theorem width_bits_beq_64 (w : Width) : (w.bits == 64) = (w == .W64) := by
  cases w <;> rfl

private theorem wp_cmpImmReg [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (swapped : Bool) (ry : Reg64) (cx vb : BitVec w.bits) (s : MachineData)
    (hry_sc : ry ∉ x64Scratch) (hry : (s.regs.get64 ry).setWidth w.bits = vb) :
    _root_.Program.wp (emitClean [moviI .r10 (cx.setWidth 64),
        if swapped then x64InsI w (.cmp (.reg (regW w ry)) (.reg (regW w .r10)))
        else x64InsI w (.cmp (.reg (regW w .r10)) (.reg (regW w ry)))]) (fun s1 =>
      X64RegFrame s s1 x64Scratch ∧ s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧
      ∀ cc : CondCode, cc.interp s1.status =
        cc.interp (if swapped then subFlags vb cx else subFlags cx vb)) E s := by
  have hry10 := (ne_of_not_mem_x64Scratch hry_sc).1
  rw [emitClean_cons, emitClean_cons, emitClean_nil]
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r10 (cx.setWidth 64))) ?_
  rintro _ rfl
  have hfr : X64RegFrame s _ x64Scratch :=
    (X64RegFrame.of_set64 s .r10 (cx.setWidth 64) s.status).mono (by simp [x64Scratch])
  cases swapped <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w _ .r10 ry)) ?_
    rintro _ rfl
    refine ⟨hfr, rfl, rfl, fun _ => ?_⟩
    rw [Reg64s.get64_set64_same, setWidth_64_setWidth,
      Reg64s.get64_set64_of_ne _ .r10 ry _ hry10.symm, hry]
  · refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w _ ry .r10)) ?_
    rintro _ rfl
    refine ⟨hfr, rfl, rfl, fun _ => ?_⟩
    rw [Reg64s.get64_set64_same, setWidth_64_setWidth,
      Reg64s.get64_set64_of_ne _ .r10 ry _ hry10.symm, hry]

private theorem opCmp_core [Host] {E : Int64 → MachineData → Prop} (w : Width) (co : CmpOp)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hc : opCmpIns w co pa pb pd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (fun s' => OpPostDst1 .bool pd (co.evalBits va vb) clob s s' ∧
        ∀ lhsFirst, x64CmpFlagsOut co w.bits pa pb pd = some lhsFirst →
          FlagCmpOk x64Mach x64Gpr s' (if lhsFirst then va else vb)
            (if lhsFirst then vb else va) false) E s := by
  have hwn : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
    cases w <;> simp [Width.bits]
  have hbw : (!x64BitWidths.contains w.bits) = false := by cases w <;> decide
  have hw64 := width_bits_beq_64 w
  cases pd with
  | vec _ => simp [opCmpIns] at hc
  | gpr rd =>
    have useSetcc (pre : List Instr) (x y : BitVec w.bits) (cond : CondCode)
        (lhsFirst : Bool)
        (hxy : x = (if lhsFirst then va else vb) ∧ y = (if lhsFirst then vb else va))
        (hfl : ∀ lf, x64CmpFlagsOut co w.bits pa pb (.gpr rd) = some lf → lf = lhsFirst)
        (hcond : cond.interp (subFlags x y) = co.evalBits va vb)
        (hc_eq : c = pre ++ setccOnlyIns rd cond) (hcl_eq : clob = maskAll)
        (hpre : _root_.Program.wp (emitClean pre) (fun s1 =>
          X64RegFrame s s1 x64Scratch ∧
          s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧
          ∀ cc : CondCode, cc.interp s1.status = cc.interp (subFlags x y)) E s) :
        _root_.Program.wp (emitClean c)
          (fun s' => OpPostDst1 .bool (.gpr rd) (co.evalBits va vb) clob s s' ∧
            ∀ lf, x64CmpFlagsOut co w.bits pa pb (.gpr rd) = some lf →
              FlagCmpOk x64Mach x64Gpr s'
                (if lf then va else vb) (if lf then vb else va) false) E s := by
      subst hc_eq; subst hcl_eq
      simp only [emitClean_append]
      refine Program.wp.append hpre ?_
      rintro s1 ⟨hr1, hm1, hz1, hst1⟩
      refine Program.wp.mono (wp_setccOnly s1 rd cond) ?_
      rintro s2 rfl
      refine ⟨⟨?_, hm1, x64_frame_of_eq ((hr1.mono (by simp)).set64 List.mem_cons_self _ _) hz1
        (updFlags_maskAll _ _)⟩, fun lf hlf => ?_⟩
      · dsimp only [Machine.PDstHolds, GprHolds]
        rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hst1 cond, hcond]
      · cases hfl lf hlf; rw [← hxy.1, ← hxy.2]; exact x64FlagCmpOk_of_subFlags hwn hst1
    cases pa with
    | imm cx =>
      cases pb with
      | imm cy =>
        simp only [opCmpIns, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; rcases hpa with rfl; rcases hpb with rfl
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) ?_
        rintro s' rfl
        exact ⟨opPostDst_gpr_bool
            (by cases co.evalBits cx cy <;> rfl) (updFlags_of_status_eq rfl _),
          fun _ hfl => by simp [x64CmpFlagsOut] at hfl⟩
      | gpr ry =>
        rcases hpa with rfl; simp only [opCmpIns] at hc
        split at hc
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          exact useSetcc _ vb cx (condOf co.swap) false ⟨rfl, rfl⟩
            (fun lf hlf => by
              simp only [x64CmpFlagsOut, hbw, Bool.false_eq_true, ↓reduceIte, hw64] at hlf
              have hcond' : (!(w == .W64) || fitsImm32 (cx.setWidth 64)) = true := hcond
              simp only [hcond', Bool.not_true, Option.some.injEq] at hlf; exact hlf.symm)
            (by rw [cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
            (wp_cmpRegImm w ry cx vb s (hargs ry (by simp [PArg.gprs])) hpb.2)
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          exact useSetcc _ cx vb (condOf co) true ⟨rfl, rfl⟩
            (fun lf hlf => by
              simp only [x64CmpFlagsOut, hbw, Bool.false_eq_true, ↓reduceIte, hw64] at hlf
              have hcond' : (!(w == .W64) || fitsImm32 (cx.setWidth 64)) = false :=
                Bool.eq_false_iff.mpr hcond
              simp only [hcond', Bool.not_false, Option.some.injEq] at hlf; exact hlf.symm)
            (cond_subFlags hwn _ _ _) rfl rfl
            (wp_cmpImmReg w false ry cx vb s (hargs ry (by simp [PArg.gprs])) hpb.2)
      | vec _ => simp [opCmpIns, cmpDirectIns] at hc
    | gpr rx =>
      cases pb with
      | vec _ => simp [opCmpIns, cmpDirectIns] at hc
      | gpr _ | imm _ =>
        simp only [opCmpIns, Option.bind_eq_bind] at hc
        rcases Option.bind_eq_some_iff.mp hc with ⟨seq, hseq, hm⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        exact useSetcc _ va vb (condOf co) true ⟨rfl, rfl⟩
          (fun lf hlf => by
            simp only [x64CmpFlagsOut, hbw, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at hlf
            exact hlf.symm)
          (cond_subFlags hwn _ _ _) rfl rfl (wp_cmpDirect w hseq hargs hpa hpb)
    | vec _ => simp [opCmpIns, cmpDirectIns] at hc
  | flag cc =>
    have finish (pre : List Instr) (x y : BitVec w.bits)
        (lhsFirst : Bool)
        (hxy : x = (if lhsFirst then va else vb) ∧ y = (if lhsFirst then vb else va))
        (hfl : ∀ lf, x64CmpFlagsOut co w.bits pa pb (.flag cc) = some lf → lf = lhsFirst)
        (hcc : cc.interp (subFlags x y) = co.evalBits va vb)
        (hc_eq : c = pre) (hcl_eq : clob = maskAll)
        (hpre : _root_.Program.wp (emitClean pre) (fun s1 =>
          X64RegFrame s s1 x64Scratch ∧
          s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧
          ∀ c0 : CondCode, c0.interp s1.status = c0.interp (subFlags x y)) E s) :
        _root_.Program.wp (emitClean c)
          (fun s' => OpPostDst1 .bool (.flag cc) (co.evalBits va vb) clob s s' ∧
            ∀ lf, x64CmpFlagsOut co w.bits pa pb (.flag cc) = some lf →
              FlagCmpOk x64Mach x64Gpr s'
                (if lf then va else vb) (if lf then vb else va) false) E s := by
      subst hc_eq; subst hcl_eq
      refine Program.wp.mono hpre ?_
      rintro s1 ⟨hr1, hm1, hz1, hst1⟩
      refine ⟨⟨?_, hm1, x64_frame_of_eq (fun r hr => hr1 r hr) hz1 (updFlags_maskAll _ _)⟩,
        fun lf hlf => ?_⟩
      · dsimp only [Machine.PDstHolds]; rw [hst1 cc, hcc]
      · cases hfl lf hlf; rw [← hxy.1, ← hxy.2]; exact x64FlagCmpOk_of_subFlags hwn hst1
    cases pa with
    | imm cx =>
      cases pb with
      | gpr ry =>
        rcases hpa with rfl; simp only [opCmpIns] at hc
        split at hc
        · rename_i hcond
          have hcc := (beq_cond_iff cc _).1 ((Bool.and_eq_true ..).mp hcond).1
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          exact finish _ vb cx false ⟨rfl, rfl⟩
            (fun lf hlf => by
              simp only [x64CmpFlagsOut, hbw, Bool.false_eq_true, ↓reduceIte, hw64] at hlf
              have hcond' :
                  (cc == condOf co.swap && (!(w == .W64) || fitsImm32 (cx.setWidth 64))) = true :=
                hcond
              simp only [hcond', ↓reduceIte, Option.some.injEq] at hlf; exact hlf.symm)
            (by rw [hcc, cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
            (wp_cmpRegImm w ry cx vb s (hargs ry (by simp [PArg.gprs])) hpb.2)
        · rename_i hnot
          have hnot' :
              (cc == condOf co.swap && (!(w == .W64) || fitsImm32 (cx.setWidth 64))) = false :=
            Bool.eq_false_iff.mpr hnot
          split at hc
          · rename_i hcc; have hcc' := (beq_cond_iff cc _).1 hcc
            simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
            exact finish _ cx vb true ⟨rfl, rfl⟩
              (fun lf hlf => by
                simp only [x64CmpFlagsOut, hbw, hw64, hnot', hcc, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hlf
                exact hlf.symm)
              (by rw [hcc', cond_subFlags hwn]) rfl rfl
              (wp_cmpImmReg w false ry cx vb s (hargs ry (by simp [PArg.gprs])) hpb.2)
          · rename_i hnot2
            split at hc <;> try contradiction
            rename_i hcc; have hcc' := (beq_cond_iff cc _).1 hcc
            simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
            have hnot2' : (cc == condOf co) = false := Bool.eq_false_iff.mpr hnot2
            have hcw_f : (!(w == .W64) || fitsImm32 (cx.setWidth 64)) = false := by
              simpa [hcc] using hnot'
            exact finish _ vb cx false ⟨rfl, rfl⟩
              (fun lf hlf => by
                simp only [x64CmpFlagsOut, hbw, hw64, hcc, Bool.true_and, hcw_f, hnot2',
                  Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlf
                exact hlf.symm)
              (by rw [hcc', cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
              (wp_cmpImmReg w true ry cx vb s (hargs ry (by simp [PArg.gprs])) hpb.2)
      | imm cy =>
        simp only [opCmpIns, Option.bind_eq_bind] at hc
        split at hc
        · rename_i hcc; have hcc' := (beq_cond_iff cc _).1 hcc
          rcases Option.bind_eq_some_iff.mp hc with ⟨seq, hseq, hm⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
          exact finish _ va vb true ⟨rfl, rfl⟩
            (fun lf hlf => by
              simp only [x64CmpFlagsOut, hbw, Bool.false_eq_true, ↓reduceIte, hcc,
                Option.some.injEq] at hlf
              exact hlf.symm)
            (by rw [hcc', cond_subFlags hwn]) rfl rfl (wp_cmpDirect w hseq hargs hpa hpb)
        · rename_i hnot
          split at hc <;> try contradiction
          rename_i hcc; have hcc' := (beq_cond_iff cc _).1 hcc
          rcases Option.bind_eq_some_iff.mp hc with ⟨seq, hseq, hm⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
          have hargs' : ∀ r ∈ (PArg.imm cy : PArg Reg64 RegMm CondCode (.bits w.bits)).gprs ++
              (PArg.imm cx : PArg Reg64 RegMm CondCode (.bits w.bits)).gprs, r ∉ x64Scratch :=
            fun r hr => by simp [PArg.gprs] at hr
          exact finish _ vb va false ⟨rfl, rfl⟩
            (fun lf hlf => by
              have hnotF : (cc == condOf co) = false := Bool.eq_false_iff.mpr fun h => hnot h
              simp only [x64CmpFlagsOut, hbw, hnotF, hcc, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hlf
              exact hlf.symm)
            (by rw [hcc', cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
            (wp_cmpDirect w hseq hargs' hpb hpa)
      | vec _ => simp [opCmpIns, cmpDirectIns] at hc
    | gpr rx =>
      cases pb with
      | vec _ => simp [opCmpIns, cmpDirectIns] at hc
      | gpr _ | imm _ =>
        simp only [opCmpIns, Option.bind_eq_bind] at hc
        split at hc
        · rename_i hcc; have hcc' := (beq_cond_iff cc _).1 hcc
          rcases Option.bind_eq_some_iff.mp hc with ⟨seq, hseq, hm⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
          exact finish _ va vb true ⟨rfl, rfl⟩
            (fun lf hlf => by
              simp only [x64CmpFlagsOut, hbw, Bool.false_eq_true, ↓reduceIte, hcc,
                Option.some.injEq] at hlf
              exact hlf.symm)
            (by rw [hcc', cond_subFlags hwn]) rfl rfl (wp_cmpDirect w hseq hargs hpa hpb)
        · rename_i hnot
          split at hc <;> try contradiction
          rename_i hcc; have hcc' := (beq_cond_iff cc _).1 hcc
          rcases Option.bind_eq_some_iff.mp hc with ⟨seq, hseq, hm⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
          have hargs' :
              ∀ r ∈ _ ++ (PArg.gpr rx : PArg Reg64 RegMm CondCode (.bits w.bits)).gprs,
                r ∉ x64Scratch :=
            fun r hr => hargs r (by simp only [List.mem_append] at hr ⊢; exact hr.symm)
          exact finish _ vb va false ⟨rfl, rfl⟩
            (fun lf hlf => by
              have hnotF : (cc == condOf co) = false := Bool.eq_false_iff.mpr fun h => hnot h
              simp only [x64CmpFlagsOut, hbw, hnotF, hcc, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hlf
              exact hlf.symm)
            (by rw [hcc', cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
            (wp_cmpDirect w hseq hargs' hpb hpa)
    | vec _ => simp [opCmpIns, cmpDirectIns] at hc

theorem opCmp_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (co : CmpOp)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hc : opCmpIns w co pa pb pd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (OpPostDst1 .bool pd (co.evalBits va vb) clob s) E s :=
  Program.wp.mono (opCmp_core w co hc hargs hpa hpb) fun _ h => h.1

theorem opCmp_flags_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (co : CmpOp)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pd : PDst Reg64 RegMm CondCode .bool}
    {lhsFirst : Bool} {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hfl : x64CmpFlagsOut co w.bits pa pb pd = some lhsFirst)
    (hc : opCmpIns w co pa pb pd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (fun s' => OpPostDst1 .bool pd (co.evalBits va vb) clob s s' ∧
        FlagCmpOk x64Mach x64Gpr s' (if lhsFirst then va else vb)
          (if lhsFirst then vb else va) false) E s :=
  Program.wp.mono (opCmp_core w co hc hargs hpa hpb) fun _ h => ⟨h.1, h.2 lhsFirst hfl⟩

theorem cond_test_uimm32_z (va cy : BitVec 64) (af neg : Bool)
    (hu : fitsUImm32 cy = true) :
    (if neg then CondCode.nz else CondCode.z).interp
      (testFlags (va.setWidth 32) (cy.setWidth 32) af) =
      (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& cy) 0#64 := by
  have heq : ((va.setWidth 32 &&& cy.setWidth 32) = 0#32) ↔ ((va &&& cy) = 0#64) := by
    simp only [fitsUImm32, beq_iff_eq] at hu
    have hhi : ∀ i, 32 ≤ i → cy.getLsbD i = false := by
      intro i hi
      have hsh := congrArg (fun b : BitVec 64 => b.getLsbD (i - 32)) hu
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at hsh
      by_cases hlt : i < 64
      · rw [Nat.add_sub_cancel' hi] at hsh
        simpa [hlt] using hsh
      · exact BitVec.getLsbD_of_ge cy i (by omega)
    constructor <;> intro h0 <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · rcases Nat.lt_or_ge i 32 with h32 | h32
      · have hg := congrArg (fun b : BitVec 32 => b.getLsbD i) h0
        simpa [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, h32, hi] using hg
      · simp [BitVec.getLsbD_and, hhi i h32]
    · have hg := congrArg (fun b : BitVec 64 => b.getLsbD i) h0
      simpa [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi] using hg
  rw [cond_testFlags_z]
  cases neg <;> by_cases h : (va &&& cy) = 0#64 <;> simp [CmpOp.evalBits, h, heq]

private theorem fallsTo_movi64 (s : MachineData) (rd : Reg64) (c0 : BitVec 64) :
    Directive.FallsTo
      (.instr (x64InsI .W64 (.mov (.reg (q rd)) (.imm (.int64 (Int64.ofBitVec c0))))))
      s (· = { s with regs := s.regs.set64 rd c0 }) := by
  intro _ _ _ _ _ hk
  simp only [t_step_simp, ConstExpr.interp!, Int64.toBitVec_ofBitVec,
    BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
  exact hk _ rfl

theorem cond_test_uimm8_z {w : Width} (hw : w = .W32 ∨ w = .W64)
    (va cy : BitVec w.bits) (af neg : Bool) (hu : fitsUImm8 (cy.setWidth 64) = true) :
    (if neg then CondCode.nz else CondCode.z).interp
      (testFlags (va.setWidth 8) (cy.setWidth 8) af) =
      (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& cy) 0#w.bits := by
  have hwle : 8 ≤ w.bits := by rcases hw with rfl | rfl <;> decide
  have hw64 : w.bits ≤ 64 := by rcases hw with rfl | rfl <;> decide
  have heq : ((va.setWidth 8 &&& cy.setWidth 8) = 0#8) ↔ ((va &&& cy) = 0#w.bits) := by
    simp only [fitsUImm8, beq_iff_eq] at hu
    have hhi : ∀ i, 8 ≤ i → i < w.bits → cy.getLsbD i = false := by
      intro i hi hlt
      have hsh := congrArg (fun b : BitVec 64 => b.getLsbD (i - 8)) hu
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, BitVec.getLsbD_setWidth] at hsh
      rw [Nat.add_sub_cancel' hi] at hsh
      simpa [show i < 64 by omega, hlt] using hsh
    constructor <;> intro h0 <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · rcases Nat.lt_or_ge i 8 with h8 | h8
      · have hg := congrArg (fun b : BitVec 8 => b.getLsbD i) h0
        simpa [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, h8, hi] using hg
      · simp [BitVec.getLsbD_and, hhi i h8 hi]
    · have hg := congrArg (fun b : BitVec w.bits => b.getLsbD i) h0
      simpa [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, show i < w.bits by omega] using hg
  rw [cond_testFlags_z]
  cases neg <;> by_cases h : (va &&& cy) = 0#w.bits <;> simp [CmpOp.evalBits, h, heq]

private theorem wp_testRegImm [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (rx : Reg64) (cy va : BitVec w.bits) (s : MachineData)
    (hrx_sc : rx ∉ x64Scratch) (hrx : (s.regs.get64 rx).setWidth w.bits = va) :
    _root_.Program.wp (emitClean (if (w == .W32 || w == .W64) && fitsUImm8 (cy.setWidth 64) then
        [x64InsI .W8 (.test (.reg (b8 rx)) (immBitsOp .W8 (cy.setWidth 8)))]
      else if w != .W64 || fitsImm32 (cy.setWidth 64) then
        [x64InsI w (.test (.reg (regW w rx)) (immBitsOp w cy))]
      else if fitsUImm32 (cy.setWidth 64) then
        [x64InsI .W32 (.test (.reg (d rx)) (immBitsOp .W32 (cy.setWidth 32)))]
      else
        [moviI .r10 (cy.setWidth 64), x64InsI w (.test (.reg (regW w rx)) (.reg (regW w .r10)))]))
      (fun s' =>
        (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
        s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        ∀ neg : Bool, (if neg then CondCode.nz else CondCode.z).interp s'.status =
          (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& cy) 0#w.bits) E s := by
  split
  · rename_i hu8
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hu8
    obtain ⟨hw3264b, hfit8⟩ := hu8
    have hw3264 : w = .W32 ∨ w = .W64 := by cases w <;> simp at hw3264b <;> simp
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_imm .W8 s rx (cy.setWidth 8))) ?_
    rintro s' ⟨af, rfl⟩
    refine ⟨fun _ _ => rfl, rfl, rfl, fun neg => ?_⟩
    have hva8 : (s.regs.get64 rx).setWidth 8 = va.setWidth 8 := by
      have hle : 8 ≤ w.bits := by rcases hw3264 with rfl | rfl <;> decide
      rw [← hrx, BitVec.setWidth_setWidth_of_le _ hle]
    rw [hva8]
    exact cond_test_uimm8_z hw3264 va cy af neg hfit8
  · split
    · simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_imm w s rx cy)) ?_
      rintro s' ⟨af, rfl⟩
      exact ⟨fun _ _ => rfl, rfl, rfl, fun neg => by rw [hrx]; exact cond_testFlags_z va cy af neg⟩
    · rename_i hnw
      have hw64 : w = .W64 := by cases w <;> first | rfl | exact absurd rfl hnw
      subst hw64
      split
      · rename_i hu
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono
          (Directive.FallsTo.wp (fallsTo_test_imm .W32 s rx (cy.setWidth 32))) ?_
        rintro s' ⟨af, rfl⟩
        refine ⟨fun _ _ => rfl, rfl, rfl, fun neg => ?_⟩
        have hva32 : (s.regs.get64 rx).setWidth 32 = va.setWidth 32 := by
          rw [← hrx, BitVec.setWidth_setWidth_of_le _ (by decide)]
        rw [hva32]
        simpa using cond_test_uimm32_z va cy af neg (by simpa using hu)
      · simp only [emitClean_cons, emitClean_nil]
        have hrx10 := (ne_of_not_mem_x64Scratch hrx_sc).1
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movi64 s .r10 (cy.setWidth 64))) ?_
        rintro s1 rfl
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg .W64 _ rx .r10)) ?_
        rintro s2 ⟨af, rfl⟩
        refine ⟨fun r hr => Reg64s.get64_set64_of_ne _ .r10 r _
          (ne_of_not_mem_x64Scratch hr).1.symm, rfl, rfl, fun neg => ?_⟩
        rw [Reg64s.get64_set64_of_ne _ .r10 rx _ hrx10.symm, hrx,
          Reg64s.get64_set64_same, setWidth_64_setWidth]
        exact cond_testFlags_z va cy af neg

private theorem wp_testDirect [Host] {E : Int64 → MachineData → Prop} (w : Width)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {c : List Instr}
    {va vb : BitVec w.bits} {s : MachineData}
    (hc : testDirectIns w pa pb = some c)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      ∀ neg : Bool, (if neg then CondCode.nz else CondCode.z).interp s'.status =
        (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w.bits) E s := by
  cases pa <;> cases pb <;> simp only [testDirectIns] at hc <;> try contradiction
  · rename_i rx ry; simp only [Option.some.injEq] at hc; subst hc
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w s rx ry)) ?_
    rintro s' ⟨af, rfl⟩
    exact ⟨fun _ _ => rfl, rfl, rfl, fun neg => by
      rw [hpa.2, hpb.2]; exact cond_testFlags_z va vb af neg⟩
  · rename_i rx cy; rcases hpb with rfl; simp only [Option.some.injEq] at hc; subst hc
    exact wp_testRegImm w rx cy va s (hargs rx (by simp [PArg.gprs])) hpa.2
  · rename_i cx ry; rcases hpa with rfl; simp only [Option.some.injEq] at hc; subst hc
    refine Program.wp.mono (wp_testRegImm w ry cx vb s (hargs ry (by simp [PArg.gprs])) hpb.2) ?_
    rintro s' ⟨hr, hm, hz, hst⟩
    exact ⟨hr, hm, hz, fun neg => by rw [hst neg, BitVec.and_comm]⟩
  · rename_i cx cy; rcases hpa with rfl; rcases hpb with rfl
    simp only [Option.some.injEq] at hc; subst hc
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r11 (cx.setWidth 64))) ?_
    rintro s1 rfl
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD _ .r10 (cy.setWidth 64))) ?_
    rintro s2 rfl
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w _ .r11 .r10)) ?_
    rintro s3 ⟨af, rfl⟩
    refine ⟨fun r hr => ?_, rfl, rfl, fun neg => ?_⟩
    · have hne := ne_of_not_mem_x64Scratch hr
      rw [Reg64s.get64_set64_of_ne _ .r10 r _ hne.1.symm,
        Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm]
    · rw [Reg64s.get64_set64_of_ne _ .r10 .r11 _ (by decide), Reg64s.get64_set64_same,
        Reg64s.get64_set64_same, setWidth_64_setWidth, setWidth_64_setWidth]
      exact cond_testFlags_z cx cy af neg

private theorem finish_boolDst_wp [Host] {E : Int64 → MachineData → Prop}
    {pd : PDst Reg64 RegMm CondCode .bool} {want : Bool} {s : MachineData}
    {pre : List Instr} {cc : CondCode}
    (hpre : _root_.Program.wp (emitClean pre) (fun s1 =>
      (∀ r, r ∉ x64Scratch → s1.regs.get64 r = s.regs.get64 r) ∧
      s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧ cc.interp s1.status = want) E s) :
    match pd with
    | .gpr rd =>
      _root_.Program.wp (emitClean (pre ++ setccOnlyIns rd cc))
        (fun s' => (x64Mach.PDstHolds s' .bool (.gpr rd) want ∧ cc.interp s'.status = want ∧
            s'.dmem = s.dmem) ∧
          x64Mach.Frame x64CondReads s s' (rd :: x64Scratch) [] maskAll) E s
    | .flag c0 =>
      c0 = cc →
      _root_.Program.wp (emitClean pre)
        (fun s' => (x64Mach.PDstHolds s' .bool (.flag c0) want ∧ cc.interp s'.status = want ∧
            s'.dmem = s.dmem) ∧
          x64Mach.Frame x64CondReads s s' x64Scratch [] maskAll) E s
    | .vec _ => True := by
  cases pd with
  | vec _ => trivial
  | gpr rd =>
    simp only [emitClean_append]
    refine Program.wp.append hpre ?_
    rintro s1 ⟨hr1, hm1, hz1, hcc⟩
    refine Program.wp.mono (wp_setccOnly s1 rd cc) ?_
    rintro s2 rfl
    refine ⟨⟨?_, hcc, hm1⟩, x64_frame_of_eq ?_ hz1 (updFlags_maskAll _ _)⟩
    · dsimp only [Machine.PDstHolds, GprHolds]
      rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hcc]
    · intro r hr
      simp only [List.mem_cons, not_or] at hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
        hr1 r (by
          simp only [x64Scratch, List.mem_cons, List.mem_nil_iff, or_false]
          exact fun h => h.elim hr.2.1 hr.2.2.1)]
  | flag c0 =>
    rintro rfl
    refine Program.wp.mono hpre ?_
    rintro s1 ⟨hr1, hm1, hz1, hcc⟩
    exact ⟨⟨hcc, hcc, hm1⟩, x64_frame_of_eq hr1 hz1 (updFlags_maskAll _ _)⟩

private theorem x64Gpr_testOp_core {h : x64Mach.Host} {k n : Nat} {neg : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {va vb : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hc0 : x64Gpr.testOp n neg pa pb pd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch) (_hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits n) pa va) (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n
        x64Mach.PDstHolds s' .bool pd res ∧
        (clob ≠ FlagMask.none →
          (if neg then CondCode.nz else CondCode.z).interp s'.status = res) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64Gpr, x64TestOp] at hc0
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  refine withWidth_elim hc fun w hn hw => ?_
  subst hn
  let want := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w.bits
  let wantCc : CondCode := if neg then .nz else .z
  cases pd with
  | vec _ => simp at hw
  | gpr rd =>
    cases pa with
    | imm cx =>
      cases pb with
      | imm cy =>
        rcases hpa with rfl; rcases hpb with rfl
        simp only [Option.some.injEq, Prod.mk.injEq] at hw; rcases hw with ⟨rfl, rfl⟩
        refine x64_fallsTo_of_wp fun {_} _ => ?_
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) ?_
        rintro s' rfl
        refine ⟨⟨?_, (fun h => absurd rfl h), rfl⟩,
          x64_frame_of_eq ?_ rfl (updFlags_of_status_eq rfl _)⟩
        · dsimp only [Machine.PDstHolds, GprHolds]
          rw [Reg64s.get64_set64_same]
          cases (if neg then CmpOp.ne else CmpOp.eq).evalBits (cx &&& cy) 0#w.bits <;> rfl
        · intro r hr; simp only [PDst.gprs, List.cons_append, List.nil_append, List.mem_cons,
            not_or] at hr
          exact Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1)
      | gpr _ | vec _ =>
        simp only [Option.bind_eq_bind] at hw
        rcases Option.bind_eq_some_iff.mp hw with ⟨t, ht, hm⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
        refine x64_fallsTo_of_wp fun {_} _ =>
          Program.wp.mono (finish_boolDst_wp (pd := .gpr rd) (cc := wantCc) (want := want)
            (Program.wp.mono (wp_testDirect w ht hargs hpa hpb) fun s1 ⟨hr, hm, hz, hst⟩ =>
              ⟨hr, hm, hz, hst neg⟩))
            fun s' ⟨⟨h1, h2, h3⟩, hfr⟩ => ⟨⟨h1, (fun _ => h2), h3⟩, hfr⟩
    | gpr _ | vec _ =>
      simp only [Option.bind_eq_bind] at hw
      rcases Option.bind_eq_some_iff.mp hw with ⟨t, ht, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (finish_boolDst_wp (pd := .gpr rd) (cc := wantCc) (want := want)
          (Program.wp.mono (wp_testDirect w ht hargs hpa hpb) fun s1 ⟨hr, hm, hz, hst⟩ =>
            ⟨hr, hm, hz, hst neg⟩))
          fun s' ⟨⟨h1, h2, h3⟩, hfr⟩ => ⟨⟨h1, (fun _ => h2), h3⟩, hfr⟩
  | flag cc =>
    simp only [Option.bind_eq_bind] at hw
    by_cases hcc : cc == wantCc
    · simp only [wantCc] at hcc
      simp only [hcc, ↓reduceIte] at hw
      have hcc' : cc = wantCc := (beq_cond_iff cc wantCc).1 hcc
      rcases Option.bind_eq_some_iff.mp hw with ⟨t, ht, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (finish_boolDst_wp (pd := .flag cc) (cc := wantCc) (want := want)
          (Program.wp.mono (wp_testDirect w ht hargs hpa hpb) fun s1 ⟨hr, hm, hz, hst⟩ =>
            ⟨hr, hm, hz, hst neg⟩) hcc')
          fun s' ⟨⟨h1, h2, h3⟩, hfr⟩ => ⟨⟨h1, (fun _ => h2), h3⟩, hfr⟩
    · simp only [wantCc] at hcc
      simp [hcc] at hw

theorem x64Gpr_testOp_spec {h : x64Mach.Host} {k n : Nat} {neg : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {va vb : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hc0 : x64Gpr.testOp n neg pa pb pd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits n) pa va) (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => x64Mach.PDstHolds s' .bool pd
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n) ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  fun hinf kont =>
    x64Gpr_testOp_core hc0 hargs hdst hpa hpb hinf fun s' ⟨h1, _, h3⟩ hfr => kont s' ⟨h1, h3⟩ hfr

theorem x64Gpr_testOp_boolFlag_spec (_ : x64Gpr.hasTestFlags = true)
    {h : x64Mach.Host} {k n : Nat} {neg : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {va vb : BitVec n} {cc : CondCode} {s : MachineData}
    {post : MachineState → Prop}
    (hcl : clob ≠ FlagMask.none)
    (hcc : x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc)
    (hc0 : x64Gpr.testOp n neg pa pb pd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits n) pa va) (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n
        x64Mach.PDstHolds s' .bool pd res ∧ x64Mach.evalCond s' cc = res ∧
          x64Mach.mem s' = x64Mach.mem s) post := by
  have hcc_eq : cc = if neg then CondCode.nz else CondCode.z := by
    cases neg <;> simp only [x64Gpr, Function.comp_apply, Option.some.injEq] at hcc <;>
      exact hcc.symm
  subst hcc_eq
  exact fun hinf kont =>
    x64Gpr_testOp_core hc0 hargs hdst hpa hpb hinf fun s' ⟨h1, h2, h3⟩ hfr =>
      kont s' ⟨h1, h2 hcl, h3⟩ hfr

private theorem wp_cmp_mem_reg [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va : BitVec w.bits) (ry : Reg64)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.cmp (.mem addr) (.reg (regW w ry)))]
      (· = { s with status := subFlags va ((s.regs.get64 ry).setWidth w.bits) }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, regW, t_step_simp, MachineData.load, Effects.All_require_read_access,
    haddr, hi] <;> exact Or.inl ⟨trivial, rfl⟩

private theorem wp_cmp_reg_mem [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va : BitVec w.bits) (ry : Reg64)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.cmp (.reg (regW w ry)) (.regOrMem (.mem addr)))]
      (· = { s with status := subFlags ((s.regs.get64 ry).setWidth w.bits) va }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, regW, t_step_simp, MachineData.load, Effects.All_require_read_access,
    haddr, hi] <;> exact Or.inl ⟨trivial, rfl⟩

theorem wp_cmp_mem_imm [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va cy : BitVec w.bits)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.cmp (.mem addr) (immBitsOp w cy))]
      (· = { s with status := subFlags va cy }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  have htr : (cy.signExtend 64).truncate w.bits = cy :=
    truncate_signExtend_64 (width_bits_le_64 w) cy
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, immBitsOp, t_step_simp, Int64.toBitVec_ofBitVec, htr,
    MachineData.load, Effects.All_require_read_access, haddr, hi] <;> exact Or.inl ⟨trivial, rfl⟩

theorem wp_test_mem_reg [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va : BitVec w.bits) (ry : Reg64)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.test (.mem addr) (.reg (regW w ry)))]
      (fun s' => ∃ af,
        s' = { s with status := testFlags va ((s.regs.get64 ry).setWidth w.bits) af })
      E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, regW, t_step_simp, MachineData.load, Effects.All_require_read_access,
    haddr, hi, Effects.All] <;> intro af <;> exact Or.inl ⟨trivial, af, rfl⟩

theorem wp_test_mem_imm [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va cy : BitVec w.bits)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.test (.mem addr) (immBitsOp w cy))]
      (fun s' => ∃ af, s' = { s with status := testFlags va cy af }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  have htr : (cy.signExtend 64).truncate w.bits = cy :=
    truncate_signExtend_64 (width_bits_le_64 w) cy
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, immBitsOp, t_step_simp, Int64.toBitVec_ofBitVec, htr,
    MachineData.load, Effects.All_require_read_access, haddr, hi, Effects.All] <;>
    intro af <;> exact Or.inl ⟨trivial, af, rfl⟩

private theorem wp_cmpMemCore [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (a : AddrArg Reg64) (swapped : Bool)
    {pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {core : List Instr}
    {va vb : BitVec w.bits} {s : MachineData}
    (hcore : cmpMemCoreIns w (addrToExprIns a).2.1 swapped pb = some core)
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch)
    (hlv : loadVal s.dmem (.bits w.bits) (a.eval s.regs.get64) = some va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean ((addrToExprIns a).1 ++ core)) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      s'.status = if swapped then subFlags vb va else subFlags va vb) E s := by
  have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_left _ hr)
  rw [emitClean_append]
  refine Program.wp.append (wp_addrToExpr s s a ha fun _ _ => rfl) ?_
  rintro s1 ⟨_, hr1, hm1, hz1, haddr1, _⟩
  dsimp only [addrToExpr] at haddr1
  have hregs11 (v : BitVec 64) : ∀ r ∈ .r10 :: a.regs,
      (s1.regs.set64 .r11 v).get64 r = s1.regs.get64 r := by
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · exact Reg64s.get64_set64_of_ne _ .r11 .r10 _ (by decide)
    · exact Reg64s.get64_set64_of_ne _ .r11 r _ (ne_of_not_mem_x64Scratch (ha r hr)).2.symm
  cases pb with
  | vec _ => simp [cmpMemCoreIns] at hcore
  | gpr ry =>
    have hry10 := (ne_of_not_mem_x64Scratch (hregs ry (by simp [PArg.gprs]))).1
    have hry : (s1.regs.get64 ry).setWidth w.bits = vb := by rw [hr1 ry hry10, hpb.2]
    cases swapped
    · simp only [cmpMemCoreIns, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcore
      subst hcore; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (wp_cmp_mem_reg w s1 _ (a.eval s.regs.get64) va ry
        (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
      rintro s2 rfl
      exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, by simp [hry]⟩
    · simp only [cmpMemCoreIns, ↓reduceIte, Option.some.injEq] at hcore
      subst hcore; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (wp_cmp_reg_mem w s1 _ (a.eval s.regs.get64) va ry
        (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
      rintro s2 rfl
      exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, by simp [hry]⟩
  | imm cy =>
    rcases hpb with rfl; cases swapped
    · simp only [cmpMemCoreIns, Bool.false_eq_true, ↓reduceIte] at hcore
      split at hcore
      · simp only [Option.some.injEq] at hcore; subst hcore
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (wp_cmp_mem_imm w s1 _ (a.eval s.regs.get64) va cy
          (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
        rintro s2 rfl
        exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, rfl⟩
      · simp only [Option.some.injEq] at hcore; subst hcore
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s1 .r11 (cy.setWidth 64))) ?_
        rintro s2 rfl
        refine Program.wp.mono (wp_cmp_mem_reg w _ _ (a.eval s.regs.get64) va .r11
          (fun {_} p => haddr1 _ (hregs11 _) p) (hm1 ▸ hlv)) ?_
        rintro s3 rfl
        refine ⟨fun r hr => ?_, hm1, hz1, ?_⟩
        · have hne := ne_of_not_mem_x64Scratch hr
          rw [Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm, hr1 r hne.1]
        · simp [Reg64s.get64_set64_same, setWidth_64_setWidth]
    · simp only [cmpMemCoreIns, ↓reduceIte, Option.some.injEq] at hcore
      subst hcore; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s1 .r11 (cy.setWidth 64))) ?_
      rintro s2 rfl
      refine Program.wp.mono (wp_cmp_reg_mem w _ _ (a.eval s.regs.get64) va .r11
        (fun {_} p => haddr1 _ (hregs11 _) p) (hm1 ▸ hlv)) ?_
      rintro s3 rfl
      refine ⟨fun r hr => ?_, hm1, hz1, ?_⟩
      · have hne := ne_of_not_mem_x64Scratch hr
        rw [Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm, hr1 r hne.1]
      · simp [Reg64s.get64_set64_same, setWidth_64_setWidth]

private theorem x64Gpr_cmpMem_core {h : x64Mach.Host} {k : Nat} {co : CmpOp} {n : Nat}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64Gpr.cmpMem co n a pb pd = some (c, clob))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (_hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => x64Mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        (∀ lhsFirst, x64CmpMemFlagsOut co pd = some lhsFirst →
          FlagCmpOk x64Mach x64Gpr s' (if lhsFirst then va else vb)
            (if lhsFirst then vb else va) false) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64Gpr, x64CmpMem] at hc0
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  have hva : x64AddrValid a = true := by cases hv : x64AddrValid a <;> simp_all [x64CmpMemIns]
  simp only [x64CmpMemIns, hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  refine withWidth_elim hc fun w hn hw => ?_
  subst hn
  have hwn : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
    cases w <;> simp [Width.bits]
  cases pd with
  | vec _ => simp at hw
  | gpr rd =>
    simp only [Option.bind_eq_bind] at hw
    rcases Option.bind_eq_some_iff.mp hw with ⟨core, hcore, hm⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
    refine x64_fallsTo_of_wp fun {_} _ => ?_
    rw [emitClean_append]
    refine Program.wp.append (wp_cmpMemCore w a false hcore hregs hlv hpb) ?_
    rintro s1 ⟨hr1, hm1, hz1, hst1⟩
    refine Program.wp.mono (wp_setccOnly s1 rd (condOf co)) ?_
    rintro s2 rfl
    refine ⟨⟨?_, fun lf hlf => ?_, hm1⟩, x64_frame_of_eq ?_ hz1 (updFlags_maskAll _ _)⟩
    · dsimp only [Machine.PDstHolds, GprHolds]
      rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hst1,
        ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true), cond_subFlags hwn co va vb]
    · simp only [x64CmpMemFlagsOut, Option.some.injEq] at hlf; subst hlf
      exact x64FlagCmpOk_of_subFlags hwn fun _ => by simp [hst1]
    · intro r hr
      simp only [PDst.gprs, List.cons_append, List.nil_append, List.mem_cons, not_or] at hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
        hr1 r (by
          simp only [x64Scratch, List.mem_cons, List.mem_nil_iff, or_false]
          exact fun h => h.elim hr.2.1 hr.2.2.1)]
  | flag cc =>
    simp only [Option.bind_eq_bind] at hw
    split at hw
    · rename_i hcc; have hcc' := (beq_cond_iff cc (condOf co)).1 hcc
      rcases Option.bind_eq_some_iff.mp hw with ⟨core, hcore, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ => ?_
      refine Program.wp.mono (wp_cmpMemCore w a false hcore hregs hlv hpb) ?_
      rintro s1 ⟨hr1, hm1, hz1, hst1⟩
      refine ⟨⟨?_, fun lf hlf => ?_, hm1⟩, x64_frame_of_eq hr1 hz1 (updFlags_maskAll _ _)⟩
      · dsimp only [Machine.PDstHolds]; simp only [hst1, hcc', Bool.false_eq_true, ↓reduceIte]
        rw [cond_subFlags hwn co va vb]
      · simp only [x64CmpMemFlagsOut, hcc, ↓reduceIte, Option.some.injEq] at hlf; subst hlf
        exact x64FlagCmpOk_of_subFlags hwn fun _ => by simp [hst1]
    · rename_i hnot
      split at hw <;> try contradiction
      rename_i hcc; have hcc' := (beq_cond_iff cc (condOf co.swap)).1 hcc
      rcases Option.bind_eq_some_iff.mp hw with ⟨core, hcore, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ => ?_
      refine Program.wp.mono (wp_cmpMemCore w a true hcore hregs hlv hpb) ?_
      rintro s1 ⟨hr1, hm1, hz1, hst1⟩
      refine ⟨⟨?_, fun lf hlf => ?_, hm1⟩, x64_frame_of_eq hr1 hz1 (updFlags_maskAll _ _)⟩
      · dsimp only [Machine.PDstHolds]; simp only [hst1, hcc', ↓reduceIte]
        rw [cond_subFlags hwn, CmpOp.swap_evalBits]
      · simp only [x64CmpMemFlagsOut, hnot, Bool.false_eq_true, ↓reduceIte, hcc,
          Option.some.injEq] at hlf; subst hlf
        exact x64FlagCmpOk_of_subFlags hwn fun _ => by simp only [hst1, ↓reduceIte, Bool.false_eq_true]

theorem x64Gpr_cmpMem_spec {h : x64Mach.Host} {k : Nat} {co : CmpOp} {n : Nat}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64Gpr.cmpMem co n a pb pd = some (c, clob))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => x64Mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  fun hinf kont =>
    x64Gpr_cmpMem_core hc0 hregs hdst hlv hpb hinf fun s' ⟨h1, _, h3⟩ hfr => kont s' ⟨h1, h3⟩ hfr

theorem x64Gpr_cmpMem_flags_spec {h : x64Mach.Host} {k : Nat} {co : CmpOp} {n : Nat}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {lhsFirst : Bool} {c : List Directive}
    {clob : FlagMask} {va vb : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hfl : x64Gpr.cmpMemFlagsOut? co pd = some lhsFirst)
    (hc0 : x64Gpr.cmpMem co n a pb pd = some (c, clob))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => x64Mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        FlagCmpOk x64Mach x64Gpr s' (if lhsFirst then va else vb)
          (if lhsFirst then vb else va) false ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  fun hinf kont =>
    x64Gpr_cmpMem_core hc0 hregs hdst hlv hpb hinf fun s' ⟨h1, h2, h3⟩ hfr =>
      kont s' ⟨h1, h2 lhsFirst hfl, h3⟩ hfr

private theorem wp_testMemCore [Host] {E : Int64 → MachineData → Prop} (w : Width) (neg : Bool)
    (a : AddrArg Reg64) {pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {ins : List Instr}
    {va : BitVec w.bits} {vb : BitVec w.bits} {s : MachineData}
    (hins : ((match pb with
      | .imm cy =>
        (singleNonZeroByte? w (cy.setWidth 64)).bind fun (k, b8) =>
          (addAddrByteOff? a k).bind fun a' =>
            if x64AddrValid a' then
              some ((addrToExprIns a').1 ++
                [x64InsI .W8 (.test (.mem (addrToExprIns a').2.1) (immBitsOp .W8 b8))])
            else none
      | _ => none) <|>
      (match pb with
        | .gpr ry => some [x64InsI w (.test (.mem (addrToExprIns a).2.1) (.reg (regW w ry)))]
        | .imm cy =>
          if w != Width.W64 || fitsImm32 (cy.setWidth 64) then
            some [x64InsI w (.test (.mem (addrToExprIns a).2.1) (immBitsOp w cy))]
          else if fitsUImm32 (cy.setWidth 64) then
            some [x64InsI .W32 (.test (.mem (addrToExprIns a).2.1)
              (immBitsOp .W32 (cy.setWidth 32)))]
          else
            some [moviI .r11 (cy.setWidth 64),
              x64InsI w (.test (.mem (addrToExprIns a).2.1) (.reg (regW w .r11)))]
        | .vec _ => none).map ((addrToExprIns a).1 ++ ·)) = some ins)
    (ha_ok : (∀ r ∈ a.regs, r ∉ x64Scratch) ∨
      (∃ rb sc disp, a = AddrArg.baseIdxDisp rb .r10 sc disp ∧
        fitsImm32 disp.toBitVec = true ∧ rb ∉ x64Scratch))
    (hpb_ns : ∀ r ∈ pb.gprs, r ∉ x64Scratch)
    (hlv : loadVal s.dmem (.bits w.bits) (a.eval s.regs.get64) = some va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean ins) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      (if neg then CondCode.nz else .z).interp s'.status =
        (if neg then CmpOp.ne else .eq).evalBits (va &&& vb) 0#w.bits) E s := by
  have ha_r11 : ∀ r ∈ a.regs, r ≠ .r11 := by
    rcases ha_ok with ha | ⟨rb, sc, disp, rfl, _, hrb⟩
    · exact fun r hr => (ne_of_not_mem_x64Scratch (ha r hr)).2
    · intro r hr; simp only [AddrArg.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (ne_of_not_mem_x64Scratch hrb).2
      · decide
  cases hnar : (match pb with
    | .imm cy =>
      (singleNonZeroByte? w (cy.setWidth 64)).bind fun (k, b8) =>
        (addAddrByteOff? a k).bind fun a' =>
          if x64AddrValid a' then
            some ((addrToExprIns a').1 ++
              [x64InsI .W8 (.test (.mem (addrToExprIns a').2.1) (immBitsOp .W8 b8))])
          else none
    | _ => none) with
  | some ins0 =>
    rw [hnar] at hins
    simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at hins
    subst hins
    cases pb with
    | gpr _ | vec _ => simp at hnar
    | imm cy =>
      rcases hpb with rfl
      rcases Option.bind_eq_some_iff.mp hnar with ⟨⟨k, b8⟩, hs, hnar2⟩
      rcases Option.bind_eq_some_iff.mp hnar2 with ⟨a', ha', hif⟩
      split at hif <;> try contradiction
      simp only [Option.some.injEq] at hif; subst hif
      obtain ⟨hw, hk, heq_bits⟩ := singleNonZeroByte?_iff w va cy k b8 hs
      obtain ⟨heval, hregs_eq, _⟩ := addAddrByteOff?_spec ha'
      have ha'_ok : (∀ r ∈ a'.regs, r ∉ x64Scratch) ∨
          (∃ rb sc disp, a' = AddrArg.baseIdxDisp rb .r10 sc disp ∧
            fitsImm32 disp.toBitVec = true ∧ rb ∉ x64Scratch) := by
        rcases ha_ok with ha | ⟨rb, sc, disp, rfl, _, hrb⟩
        · exact Or.inl (hregs_eq ▸ ha)
        · simp only [addAddrByteOff?] at ha'; split at ha' <;> try contradiction
          rename_i hfit'
          simp only [Option.some.injEq] at ha'; subst ha'
          exact Or.inr ⟨rb, sc, _, rfl, hfit', hrb⟩
      have hbytes : k < (Ty.bits w.bits).bytes := by
        rcases hw with rfl | rfl | rfl <;> exact hk
      have hw' : w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
        rcases hw with rfl | rfl | rfl <;> simp [Width.bits]
      have hlv8 : loadVal s.dmem (.bits 8) (a'.eval s.regs.get64) =
          some ((va >>> (8 * k)).truncate 8) := by
        rw [heval s.regs.get64]
        exact loadVal_bits_byte hw' hbytes hlv
      rw [emitClean_append]
      refine Program.wp.append (wp_addrToExpr_or_r10 s a' ha'_ok) ?_
      rintro s1 ⟨_, hr1, _, hm1, hz1, haddr1⟩
      dsimp only [addrToExpr] at haddr1
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (wp_test_mem_imm .W8 s1 _ (a'.eval s.regs.get64)
        ((va >>> (8 * k)).truncate 8) b8
        (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv8)) ?_
      rintro s2 ⟨af, rfl⟩
      refine ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, ?_⟩
      rw [cond_testFlags_z]
      cases neg <;> simp [CmpOp.evalBits, heq_bits]
  | none =>
    rw [hnar] at hins
    simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hins
    rcases Option.map_eq_some_iff.mp hins with ⟨core, hcore, rfl⟩
    rw [emitClean_append]
    refine Program.wp.append (wp_addrToExpr_or_r10 s a ha_ok) ?_
    rintro s1 ⟨_, hr1, _, hm1, hz1, haddr1⟩
    dsimp only [addrToExpr] at haddr1
    cases pb with
    | vec _ => simp at hcore
    | gpr ry =>
      simp only [Option.some.injEq] at hcore; subst hcore; simp only [emitClean_cons, emitClean_nil]
      have hry10 := (ne_of_not_mem_x64Scratch (hpb_ns ry (by simp [PArg.gprs]))).1
      have hry : (s1.regs.get64 ry).setWidth w.bits = vb := by rw [hr1 ry hry10, hpb.2]
      refine Program.wp.mono (wp_test_mem_reg w s1 _ (a.eval s.regs.get64) va ry
        (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
      rintro s2 ⟨af, rfl⟩
      exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1,
        by rw [hry]; exact cond_testFlags_z va vb af neg⟩
    | imm cy =>
      rcases hpb with rfl; dsimp only at hcore; split at hcore
      · simp only [Option.some.injEq] at hcore; subst hcore
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (wp_test_mem_imm w s1 _ (a.eval s.regs.get64) va cy
          (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
        rintro s2 ⟨af, rfl⟩
        exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1,
          cond_testFlags_z va cy af neg⟩
      · rename_i hnw
        have hw64 : w = .W64 := by cases w <;> first | rfl | exact absurd rfl hnw
        subst hw64
        split at hcore
        · rename_i hu
          simp only [Option.some.injEq] at hcore; subst hcore
          simp only [emitClean_cons, emitClean_nil]
          have hlv32 : loadVal s1.dmem (.bits 32) (a.eval s.regs.get64) =
              some (va.setWidth 32) := by
            simpa [BitVec.truncate_eq_setWidth] using
              loadVal_bits_truncate (.inr (.inr rfl)) (.inr (.inr rfl)) (by decide) (hm1 ▸ hlv)
          refine Program.wp.mono (wp_test_mem_imm .W32 s1 _ (a.eval s.regs.get64)
            (va.setWidth 32) (cy.setWidth 32)
            (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) hlv32) ?_
          rintro s2 ⟨af, rfl⟩
          exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1,
            cond_test_uimm32_z va cy af neg (by simpa using hu)⟩
        · simp only [Option.some.injEq] at hcore; subst hcore
          simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movi64 s1 .r11 (cy.setWidth 64))) ?_
          rintro s2 rfl
          have hregs11 : ∀ r ∈ .r10 :: a.regs,
              (s1.regs.set64 .r11 (cy.setWidth 64)).get64 r = s1.regs.get64 r := by
            intro r hr; rcases List.mem_cons.mp hr with rfl | hr
            · exact Reg64s.get64_set64_of_ne _ .r11 .r10 _ (by decide)
            · exact Reg64s.get64_set64_of_ne _ .r11 r _ (ha_r11 r hr).symm
          refine Program.wp.mono (wp_test_mem_reg .W64 _ _ (a.eval s.regs.get64) va .r11
            (fun {_} p => haddr1 _ hregs11 p) (hm1 ▸ hlv)) ?_
          rintro s3 ⟨af, rfl⟩
          refine ⟨fun r hr => ?_, hm1, hz1, ?_⟩
          · have hne := ne_of_not_mem_x64Scratch hr
            rw [Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm, hr1 r hne.1]
          · rw [Reg64s.get64_set64_same, setWidth_64_setWidth]
            exact cond_testFlags_z va cy af neg

theorem wp_x64TestMemIns [Host] {E : Int64 → MachineData → Prop} {n : Nat} {neg : Bool}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {ci : List Instr} {clob : FlagMask}
    {va vb : BitVec n} {s : MachineData}
    (hc : x64TestMemIns n neg a pb pd = some (ci, clob))
    (ha_ok : (∀ r ∈ a.regs, r ∉ x64Scratch) ∨
      (∃ rb sc disp, a = AddrArg.baseIdxDisp rb .r10 sc disp ∧
        fitsImm32 disp.toBitVec = true ∧ rb ∉ x64Scratch))
    (hpb_ns : ∀ r ∈ pb.gprs, r ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      (let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n
       x64Mach.PDstHolds s' .bool pd res ∧
       (if neg then CondCode.nz else CondCode.z).interp s'.status = res ∧
       x64Mach.mem s' = x64Mach.mem s) ∧
      x64Mach.Frame x64Gpr.condReads s s' (pd.gprs ++ x64Scratch) [] clob) E s := by
  have hva : x64AddrValid a = true := by cases hv : x64AddrValid a <;> simp_all [x64TestMemIns]
  simp only [x64TestMemIns, hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  refine withWidth_elim hc fun w hn hw => ?_
  subst hn
  let want := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w.bits
  let wantCc : CondCode := if neg then .nz else .z
  cases pd with
  | vec _ => simp at hw
  | gpr rd =>
    simp only [Option.bind_eq_bind] at hw
    rcases Option.bind_eq_some_iff.mp hw with ⟨ins, hins, hm⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
    exact finish_boolDst_wp (pd := .gpr rd) (cc := wantCc) (want := want)
      (wp_testMemCore w neg a hins ha_ok hpb_ns hlv hpb)
  | flag cc =>
    simp only [Option.bind_eq_bind] at hw
    by_cases hcc : cc == wantCc
    · simp only [wantCc] at hcc
      simp only [hcc, ↓reduceIte] at hw
      have hcc' := (beq_cond_iff cc wantCc).1 hcc
      rcases Option.bind_eq_some_iff.mp hw with ⟨ins, hins, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      exact finish_boolDst_wp (pd := .flag cc) (cc := wantCc) (want := want)
        (wp_testMemCore w neg a hins ha_ok hpb_ns hlv hpb) hcc'
    · simp only [wantCc] at hcc
      simp [hcc] at hw

private theorem x64Gpr_testMem_core {h : x64Mach.Host} {k n : Nat} {neg : Bool}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64Gpr.testMem n neg a pb pd = some (c, clob))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (_hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n
        x64Mach.PDstHolds s' .bool pd res ∧
        (if neg then CondCode.nz else CondCode.z).interp s'.status = res ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  dsimp only [x64Gpr, x64TestMem] at hc0
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  refine x64_fallsTo_of_wp fun {_} _ =>
    wp_x64TestMemIns hc (Or.inl fun r hr => hregs r (List.mem_append_left _ hr))
      (fun r hr => hregs r (List.mem_append_right _ hr)) hlv hpb

theorem x64Gpr_testMem_spec {h : x64Mach.Host} {k n : Nat} {neg : Bool}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64Gpr.testMem n neg a pb pd = some (c, clob))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => x64Mach.PDstHolds s' .bool pd
          ((if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n) ∧
        x64Mach.mem s' = x64Mach.mem s) post :=
  fun hinf kont =>
    x64Gpr_testMem_core hc0 hregs hdst hlv hpb hinf fun s' ⟨h1, _, h3⟩ hfr => kont s' ⟨h1, h3⟩ hfr

theorem x64Gpr_testMem_boolFlag_spec (_ : x64Gpr.hasTestFlags = true)
    {h : x64Mach.Host} {k n : Nat} {neg : Bool}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    {va vb : BitVec n} {cc : CondCode} {s : MachineData} {post : MachineState → Prop}
    (_hcl : clob ≠ FlagMask.none)
    (hcc : x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc)
    (hc0 : x64Gpr.testMem n neg a pb pd = some (c, clob))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n
        x64Mach.PDstHolds s' .bool pd res ∧ x64Mach.evalCond s' cc = res ∧
          x64Mach.mem s' = x64Mach.mem s) post := by
  have hcc_eq : cc = if neg then CondCode.nz else CondCode.z := by
    cases neg <;> simp only [x64Gpr, Function.comp_apply, Option.some.injEq] at hcc <;>
      exact hcc.symm
  subst hcc_eq
  exact x64Gpr_testMem_core hc0 hregs hdst hlv hpb

/-! ## 2. `opSelect_spec` (`cmovcc`, never branching) -/

theorem fallsTo_cmovcc (cw : Width) (hcw : cw = .W32 ∨ cw = .W64) (cc : CondCode)
    (s : MachineData) (rd rs : Reg64) :
    Directive.FallsTo (insW cw (.cmovcc cc (regW cw rd) (.reg (regW cw rs)))) s
      (· = { s with regs := (s.regs.set64 rd
        ((if cc.interp s.status then (s.regs.get64 rs).setWidth cw.bits
          else (s.regs.get64 rd).setWidth cw.bits).setWidth 64)) }) := by
  intro _ _ _ _ _ hk
  rcases hcw with rfl | rfl
  · simp only [insW, regW, t_step_simp, Reg64s.set, BitVec.zeroExtend_eq_setWidth, Width.bits]
    exact hk _ rfl
  · simp only [insW, regW, t_step_simp, Reg64s.set]
    exact hk _ rfl

private theorem select_cmov_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w cw : Width)
    (hcw : cw = .W32 ∨ cw = .W64) (hwle : w.bits ≤ cw.bits) (hcw32 : w = .W32 → cw = .W32)
    (cc' : CondCode) (rd src : Reg64) (tVal fVal want : BitVec w.bits)
    (s s1 : MachineData)
    (hwant : (if cc'.interp s.status then tVal else fVal) = want)
    (hrd1 : (s1.regs.get64 rd).setWidth w.bits = fVal)
    (hsrc : (s1.regs.get64 src).setWidth w.bits = tVal)
    (hfr1 : X64RegFrame s s1 (rd :: x64Scratch))
    (hm1 : s1.dmem = s.dmem) (hz1 : s1.zmms = s.zmms) (hst1 : s1.status = s.status) :
    _root_.Program.wp [insW cw (.cmovcc cc' (regW cw rd) (.reg (regW cw src)))]
      (SelectPost z32 w rd want maskNone s) E s1 := by
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmovcc cw hcw cc' s1 rd src)) ?_
  rintro _ rfl
  refine ⟨?_, fun _ hw => ?_, hfr1.set64 List.mem_cons_self _ s1.status, hm1, hz1,
    updFlags_of_status_eq hst1 _⟩
  · rw [Reg64s.get64_set64_same, BitVec.setWidth_setWidth_of_le _ (width_bits_le_64 w), hst1,
      ← hwant]
    cases cc'.interp s.status
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_setWidth_of_le _ hwle, hrd1]
    · simp only [↓reduceIte, BitVec.setWidth_setWidth_of_le _ hwle, hsrc]
  · have hcw32' : cw = .W32 := hcw32 hw
    subst hw hcw32'
    rw [Reg64s.get64_set64_same, hst1, ← hwant]
    cases cc'.interp s.status
    · simp only [Bool.false_eq_true, ↓reduceIte, Width.bits, hrd1]
    · simp only [↓reduceIte, Width.bits, hsrc]

private theorem wp_selectFlagSeq_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (cc : CondCode)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {c : List Instr}
    {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hz : z32 = true → w = .W32 ∧ ∀ ra, ¬(pa = .gpr ra ∧ pb = .gpr ra ∧ ra = rd))
    (hc : selectFlagSeqIns w cc pa pb rd = some (c, clob))
    (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (SelectPost z32 w rd (if cc.interp s.status then va else vb) clob s) E s := by
  let cw : Width := if w == .W64 then .W64 else .W32
  have hcw : cw = .W32 ∨ cw = .W64 := by cases w <;> simp [cw]
  have hwle : w.bits ≤ cw.bits := by cases w <;> simp [cw, Width.bits]
  have hcw32 : w = .W32 → cw = .W32 := fun h => by subst h; rfl
  have hrd10 := (ne_of_not_mem_x64Scratch hrd).1
  cases pa with
  | vec _ => cases pb <;> simp [selectFlagSeqIns] at hc
  | gpr ra =>
    have hra : (s.regs.get64 ra).setWidth w.bits = va := hpa.2
    cases pb with
    | vec _ => simp [selectFlagSeqIns] at hc
    | gpr rb =>
      simp only [selectFlagSeqIns] at hc
      by_cases hab : ra == rb
      · have heq := (beq_reg64_iff ra rb).1 hab; subst rb
        simp only [hab, ↓reduceIte] at hc
        have hv : va = vb := hra.symm.trans hpb.2
        have hwant_eq : (if cc.interp s.status then va else vb) = va := by
          subst hv; cases cc.interp s.status <;> rfl
        by_cases har : ra == rd
        · have heq := (beq_reg64_iff ra rd).1 har; subst ra
          simp only [har, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          exact _root_.Program.wp_nil ⟨by rw [hwant_eq, hra],
            fun hz1 _ => absurd ⟨rfl, rfl, rfl⟩ ((hz hz1).2 rd),
            X64RegFrame.refl _ _, rfl, rfl, updFlags_of_status_eq rfl _⟩
        · simp only [har, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW cw s rd ra)) ?_
          rintro _ rfl
          refine ⟨by rw [hwant_eq, Reg64s.get64_set64_same, setWidth_movWVal_of_le cw hwle, hra],
            fun _ hw => by subst hw; simp [show cw = .W32 from rfl, movWVal, hwant_eq, hra],
            (X64RegFrame.of_set64 s rd _ s.status).mono (by simp), rfl, rfl,
            updFlags_of_status_eq rfl _⟩
      · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hc
        have hrb : (s.regs.get64 rb).setWidth w.bits = vb := hpb.2
        by_cases hrbd : rd == rb
        · have heq := (beq_reg64_iff rd rb).1 hrbd; subst rb
          simp only [hrbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          exact select_cmov_wp z32 w cw hcw hwle hcw32 cc rd ra va vb _ s s rfl hrb hra
            (X64RegFrame.refl _ _) rfl rfl rfl
        · simp only [hrbd, Bool.false_eq_true, ↓reduceIte] at hc
          by_cases hrad : rd == ra
          · have heq := (beq_reg64_iff rd ra).1 hrad; subst ra
            simp only [hrad, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩
            simp only [emitClean_cons, emitClean_nil]
            exact select_cmov_wp z32 w cw hcw hwle hcw32 (x64NegCond cc) rd rb vb va _ s s
              (by rw [x64NegCond_interp]; cases cc.interp s.status <;> rfl)
              hra hrb (X64RegFrame.refl _ _) rfl rfl rfl
          · simp only [hrad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩
            simp only [emitClean_cons, emitClean_nil]
            have hrad_ne : ra ≠ rd := fun h => hrad ((beq_reg64_iff rd ra).2 h.symm)
            refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movW cw s rd rb)) ?_; rintro _ rfl
            exact select_cmov_wp z32 w cw hcw hwle hcw32 cc rd ra va vb _ s _ rfl
              (by rw [Reg64s.get64_set64_same, setWidth_movWVal_of_le cw hwle, hrb])
              (by rw [Reg64s.get64_set64_of_ne _ rd ra _ hrad_ne.symm, hra])
              ((X64RegFrame.of_set64 s rd _ s.status).mono (by simp)) rfl rfl rfl
    | imm cb =>
      rcases hpb with rfl; simp only [selectFlagSeqIns] at hc
      have ha10 := (ne_of_not_mem_x64Scratch (hargs ra (by simp [PArg.gprs]))).1
      by_cases hrad : rd == ra
      · have heq := (beq_reg64_iff rd ra).1 hrad; subst ra
        simp only [hrad, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r10 (cb.setWidth 64))) ?_
        rintro _ rfl
        exact select_cmov_wp z32 w cw hcw hwle hcw32 (x64NegCond cc) rd .r10 cb va _ s _
          (by rw [x64NegCond_interp]; cases cc.interp s.status <;> rfl)
          (by rw [Reg64s.get64_set64_of_ne _ .r10 rd _ ha10.symm, hra])
          (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth])
          ((X64RegFrame.of_set64 s .r10 _ s.status).mono (by simp [x64Scratch])) rfl rfl rfl
      · simp only [hrad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        have hrad_ne : ra ≠ rd := fun h => hrad ((beq_reg64_iff rd ra).2 h.symm)
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s rd (cb.setWidth 64))) ?_
        rintro _ rfl
        exact select_cmov_wp z32 w cw hcw hwle hcw32 cc rd ra va cb _ s _ rfl
          (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth])
          (by rw [Reg64s.get64_set64_of_ne _ rd ra _ hrad_ne.symm, hra])
          ((X64RegFrame.of_set64 s rd _ s.status).mono (by simp)) rfl rfl rfl
  | imm ca =>
    rcases hpa with rfl
    cases pb with
    | vec _ => simp [selectFlagSeqIns] at hc
    | gpr rb =>
      simp only [selectFlagSeqIns] at hc
      have hb10 := (ne_of_not_mem_x64Scratch (hargs rb (by simp [PArg.gprs]))).1
      have hrb : (s.regs.get64 rb).setWidth w.bits = vb := hpb.2
      by_cases hrbd : rd == rb
      · have heq := (beq_reg64_iff rd rb).1 hrbd; subst rb
        simp only [hrbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r10 (ca.setWidth 64))) ?_
        rintro _ rfl
        exact select_cmov_wp z32 w cw hcw hwle hcw32 cc rd .r10 ca vb _ s _ rfl
          (by rw [Reg64s.get64_set64_of_ne _ .r10 rd _ hb10.symm, hrb])
          (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth])
          ((X64RegFrame.of_set64 s .r10 _ s.status).mono (by simp [x64Scratch])) rfl rfl rfl
      · simp only [hrbd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        have hrbd_ne : rb ≠ rd := fun h => hrbd ((beq_reg64_iff rd rb).2 h.symm)
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64))) ?_
        rintro _ rfl
        exact select_cmov_wp z32 w cw hcw hwle hcw32 (x64NegCond cc) rd rb vb ca _ s _
          (by rw [x64NegCond_interp]; cases cc.interp s.status <;> rfl)
          (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth])
          (by rw [Reg64s.get64_set64_of_ne _ rd rb _ hrbd_ne.symm, hrb])
          ((X64RegFrame.of_set64 s rd _ s.status).mono (by simp)) rfl rfl rfl
    | imm cb =>
      rcases hpb with rfl; simp only [selectFlagSeqIns] at hc
      by_cases hcc_eq : (ca == cb) = true
      · have hcab := beq_iff_eq.mp hcc_eq; subst hcab
        simp only [hcc_eq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64))) ?_
        rintro _ rfl
        have hw0 : (if cc.interp s.status then ca else ca) = ca := by
          cases cc.interp s.status <;> rfl
        refine ⟨by rw [Reg64s.get64_set64_same, setWidth_64_setWidth, hw0],
          fun _ hw => by subst hw; rw [Reg64s.get64_set64_same, hw0],
          (X64RegFrame.of_set64 s rd _ s.status).mono (by simp), rfl, rfl,
          updFlags_of_status_eq rfl _⟩
      · simp only [hcc_eq, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases h10 : (ca == 1#w.bits && cb == 0#w.bits) = true
        · rcases Bool.and_eq_true_iff.mp h10 with ⟨h1, h0⟩
          have h1' := beq_iff_eq.mp h1; have h0' := beq_iff_eq.mp h0
          simp only [h10, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          refine Program.wp.mono (wp_setccMove s rd cc) ?_
          rintro _ rfl
          have hw0 : (if cc.interp s.status then ca else cb) =
              BitVec.ofNat w.bits (cc.interp s.status).toNat := by
            rw [h1', h0']; cases cc.interp s.status <;> rfl
          refine ⟨by
              rw [Reg64s.get64_set64_same, hw0]; cases w <;> cases cc.interp s.status <;> rfl,
            fun _ hw => by
              subst hw; rw [Reg64s.get64_set64_same, hw0]
              cases cc.interp s.status <;> rfl,
            (X64RegFrame.of_set64 s rd _ s.status).mono (by simp), rfl, rfl,
            updFlags_of_status_eq rfl _⟩
        · simp only [h10, Bool.false_eq_true, ↓reduceIte] at hc
          by_cases h01 : (ca == 0#w.bits && cb == 1#w.bits) = true
          · rcases Bool.and_eq_true_iff.mp h01 with ⟨h0, h1⟩
            have h0' := beq_iff_eq.mp h0; have h1' := beq_iff_eq.mp h1
            simp only [h01, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩
            refine Program.wp.mono (wp_setccMove s rd (x64NegCond cc)) ?_
            rintro _ rfl
            have hw0 : (if cc.interp s.status then ca else cb) =
                BitVec.ofNat w.bits ((x64NegCond cc).interp s.status).toNat := by
              rw [h0', h1', x64NegCond_interp]; cases cc.interp s.status <;> rfl
            refine ⟨by
                rw [Reg64s.get64_set64_same, hw0]
                cases w <;> cases (x64NegCond cc).interp s.status <;> rfl,
              fun _ hw => by
                subst hw; rw [Reg64s.get64_set64_same, hw0]
                cases (x64NegCond cc).interp s.status <;> rfl,
              (X64RegFrame.of_set64 s rd _ s.status).mono (by simp), rfl, rfl,
              updFlags_of_status_eq rfl _⟩
          · simp only [h01, Bool.false_eq_true, ↓reduceIte] at hc
            cases hm : selectFlagMaskIns w cc ca cb rd with
            | some res =>
              rw [hm] at hc; simp only [Option.some.injEq] at hc; subst hc
              refine Program.wp.mono (wp_selectFlagMask_z z32 w cc hm) ?_
              rintro s' ⟨h1, h2, hfr, hdm, hzm, hcl⟩
              exact ⟨h1, h2, hfr.mono (by simp), hdm, hzm, hcl ▸ updFlags_maskAll _ _⟩
            | none =>
              rw [hm] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl⟩
              simp only [emitClean_cons, emitClean_nil]
              refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s rd (cb.setWidth 64))) ?_
              rintro _ rfl
              refine Program.wp.cons
                (Directive.FallsTo.wp (fallsTo_moviD _ .r10 (ca.setWidth 64))) ?_
              rintro _ rfl
              exact select_cmov_wp z32 w cw hcw hwle hcw32 cc rd .r10 ca cb _ s _ rfl
                (by rw [Reg64s.get64_set64_of_ne _ .r10 rd _ hrd10.symm, Reg64s.get64_set64_same,
                  setWidth_64_setWidth])
                (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth])
                (((X64RegFrame.of_set64 s rd _ s.status).mono (by simp)).set64
                  (by simp [x64Scratch]) _ s.status)
                rfl rfl rfl

private theorem opSelect_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {b : Bool} {va vb : BitVec w.bits} {s : MachineData}
    (hz : z32 = true → w = .W32 ∧
      match pc with
      | .imm b0 => (if b0 then pa else pb) ≠ .gpr rd
      | .flag _ | .gpr _ => ∀ ra, ¬(pa = .gpr ra ∧ pb = .gpr ra ∧ ra = rd)
      | .vec _ => False)
    (hc : opSelectIns w pc pa pb rd = some (c, clob))
    (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pc.gprs ++ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpc : x64Mach.PArgHolds s .bool pc b)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpPostZ z32 w rd (if b then va else vb) clob s) E s := by
  have hab : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch := fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact hargs r (List.mem_append.2 (.inl (List.mem_append.2 (.inr hr))))
    · exact hargs r (List.mem_append.2 (.inr hr))
  cases pc with
  | vec _ => simp [opSelectIns] at hc
  | imm b0 =>
    rcases hpc with rfl; unfold opSelectIns at hc
    cases z32
    · cases b0 <;> exact Program.wp.mono (opCopyBits_spec w hc (by assumption))
        fun _ h => ⟨h, fun h0 => by cases h0⟩
    · obtain ⟨rfl, hne⟩ := hz rfl
      cases b0 <;> exact opCopyBits_zero32_spec hne hc (by assumption)
  | flag cc =>
    simp only [opSelectIns] at hc
    have hcc : cc.interp s.status = b := hpc
    refine Program.wp.mono (wp_selectFlagSeq_z z32 w cc hz hc hrd hab hpa hpb) ?_
    rintro s' ⟨hrd', hzr, hfr, hm', hz', huf'⟩
    exact OpPostZ.of_regFrame (by rw [hrd', hcc]) (fun hz1 hw => by rw [hzr hz1 hw, hcc])
      hm' hfr hz' huf'
  | gpr rc =>
    simp only [opSelectIns] at hc
    split at hc
    · rename_i res hfast
      simp only [Option.some.injEq] at hc; subst hc
      cases pa with
      | gpr _ | vec _ => simp at hfast
      | imm ca =>
        cases pb with
        | gpr _ | vec _ => simp at hfast
        | imm cb =>
          rcases hpa with rfl; rcases hpb with rfl
          refine Program.wp.mono (wp_selectGprMask_z z32 w rc hfast hpc) ?_
          rintro s' ⟨hrd', hzr, hfr, hm', hz', huf'⟩
          exact OpPostZ.of_regFrame hrd' hzr hm' (hfr.mono (by simp)) hz' huf'
    · rcases Option.map_eq_some_iff.mp hc with ⟨⟨seq, cl0⟩, hseq, hm⟩
      simp only [Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      simp only [emitClean_cons]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_testb_self s rc hpc)) ?_
      rintro s1 ⟨st1, rfl, hnz⟩
      have hpa1 : x64Mach.PArgHolds { s with status := st1 } (.bits w.bits) pa va := by
        cases pa <;> exact hpa
      have hpb1 : x64Mach.PArgHolds { s with status := st1 } (.bits w.bits) pb vb := by
        cases pb <;> exact hpb
      refine Program.wp.mono (wp_selectFlagSeq_z z32 w .nz hz hseq hrd hab hpa1 hpb1) ?_
      rintro s2 ⟨hrd', hzr, hfr, hm', hz', _⟩
      exact OpPostZ.of_regFrame (by rw [hrd', hnz]) (fun hz1 hw => by rw [hzr hz1 hw, hnz])
        hm' hfr hz' (updFlags_maskAll _ _)

theorem opSelect_spec [Host] {E : Int64 → MachineData → Prop} (w : Width)
    {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {b : Bool} {va vb : BitVec w.bits} {s : MachineData}
    (hc : opSelectIns w pc pa pb rd = some (c, clob))
    (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pc.gprs ++ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpc : x64Mach.PArgHolds s .bool pc b)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpPost1 (.bits w.bits) rd (if b then va else vb) clob s) E s :=
  Program.wp.mono (opSelect_z false w (fun h => by cases h) hc hrd hargs hpc hpa hpb) fun _ h => h.1

theorem opSelect_zero32_spec [Host] {E : Int64 → MachineData → Prop}
    {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {b : Bool} {va vb : BitVec 32} {s : MachineData}
    (hz : match pc with
      | .imm b0 => (if b0 then pa else pb) ≠ .gpr rd
      | .flag _ | .gpr _ => ∀ ra, ¬(pa = .gpr ra ∧ pb = .gpr ra ∧ ra = rd)
      | .vec _ => False)
    (hc : opSelectIns .W32 pc pa pb rd = some (c, clob))
    (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pc.gprs ++ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpc : x64Mach.PArgHolds s .bool pc b)
    (hpa : x64Mach.PArgHolds s (.bits 32) pa va)
    (hpb : x64Mach.PArgHolds s (.bits 32) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpPostZ true .W32 rd (if b then va else vb) clob s) E s :=
  opSelect_z true .W32 (fun _ => ⟨rfl, hz⟩) hc hrd hargs hpc hpa hpb

/-! ## 3. `opShift_spec` (`shl`/`lshr`/`ashr`/`rotl`/`rotr`, BMI2 + 8/16-bit mask trap) -/

theorem reg64s_ext {r1 r2 : Reg64s} (h : ∀ r : Reg64, r1.get64 r = r2.get64 r) :
    r1 = r2 :=
  Reg64s.ext_get64 h

theorem ShiftKind.eval_zero {n : Nat} (sk : ShiftKind) (x : BitVec n) : sk.eval x 0 = x := by
  cases sk with
  | rotl | rotr => apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [ShiftKind.eval, hi]
  | shl | lshr | ashr => simp [ShiftKind.eval]

private theorem shiftMask_imm_eq (w : Width) (c : BitVec w.bits) :
    ∀ [Labels] (p : Std.Rco Int64) (s : MachineData),
      (ShiftCountExpr.imm8 (.int64 (Int64.ofNat (c.toNat % w.bits)))).interpMasked s p w =
        c.toNat % w.bits := by
  intro _ p s
  have hlt := Nat.mod_lt c.toNat (width_bits_pos w)
  have h5 : (31 : Nat) = 2 ^ 5 - 1 := rfl
  have h6 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  cases w <;>
    simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!,
      BitVec.take, BitVec.extractLsb'_toNat, Int64.ofNat, Int64.toBitVec,
      BitVec.toNat_ofNat, Width.bits, Nat.shiftRight_zero, h5, h6,
      Nat.and_two_pow_sub_one_eq_mod] at hlt ⊢ <;> omega

private theorem setRegW_eq_set64_z (w : Width) (s : MachineData) (rd : Reg64) (v : w.type)
    (st : StatusFlags) :
    ∃ rv, rv.setWidth w.bits = v ∧ (w = .W32 → rv = v.setWidth 64) ∧
      ({ s with regs := s.regs.set (regW w rd) v, status := st } : MachineData) =
        { s with regs := s.regs.set64 rd rv, status := st } := by
  cases w <;> simp only [regW, Reg64s.set]
  · exact ⟨_, replaceLow_setWidth_le (by decide) _ _, (fun h => by cases h), rfl⟩
  · exact ⟨_, replaceLow_setWidth_le (by decide) _ _, (fun h => by cases h), rfl⟩
  · exact ⟨_, by simp [Width.bits], (fun _ => by simp), rfl⟩
  · exact ⟨_, rfl, (fun h => by cases h), rfl⟩

theorem setRegW_eq_set64 (w : Width) (s : MachineData) (rd : Reg64) (v : w.type)
    (st : StatusFlags) :
    ∃ rv, rv.setWidth w.bits = v ∧
      ({ s with regs := s.regs.set (regW w rd) v, status := st } : MachineData) =
        { s with regs := s.regs.set64 rd rv, status := st } :=
  let ⟨rv, h1, _, h2⟩ := setRegW_eq_set64_z w s rd v st; ⟨rv, h1, h2⟩

private theorem directive_interp_insW [Labels] (w : Width) (op : Operation w) (s : MachineData)
    (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    (insW w op).interp s p next jmp =
      require_exec_access p (fun _ => @Operation.interp _ ⟨.W64⟩ w op p s next jmp) := by
  cases w <;> rfl

private theorem reg64s_get_regW (regs : Reg64s) (w : Width) (r : Reg64) :
    regs.get (regW w r) = (regs.get64 r).setWidth w.bits := by
  cases w <;> simp only [regW, t_step_simp, BitVec.setWidth_eq]

private theorem effects_all_ite_undefined {α : Type} [NondetSupportingType α] (c : Bool) (v : α)
    (k : α → Effects) (P : MachineState → Prop) (h : ∀ x, (k x).All P) :
    (if c = true then k v else undefined k).All P := by
  cases c with
  | false => exact h
  | true => exact h v

private theorem fallsTo_shiftW_z (w : Width) (sk : ShiftKind) (s : MachineData) (rd : Reg64)
    (ce : ShiftCountExpr) (k : Nat) (hk_lt : k < w.bits)
    (hk : ∀ [Labels] (p : Std.Rco Int64), ce.interpMasked s p w = k) :
    Directive.FallsTo (insW w (sk.toOp (.reg (regW w rd)) ce)) s (fun s' =>
      ∃ rv status, rv.setWidth w.bits = sk.eval ((s.regs.get64 rd).setWidth w.bits) k ∧
        (w = .W32 → rv = (sk.eval ((s.regs.get64 rd).setWidth w.bits) k).setWidth 64) ∧
        (sk.isRot = true → status.pf = s.status.pf ∧ status.zf = s.status.zf ∧ status.sf = s.status.sf) ∧
        s' = { s with regs := s.regs.set64 rd rv, status }) := by
  intro _ p next _ P hcont
  let a : BitVec w.bits := (s.regs.get64 rd).setWidth w.bits
  have finish : ∀ (st : StatusFlags) (v : BitVec w.bits),
      v = sk.eval a k →
      (sk.isRot = true → st.pf = s.status.pf ∧ st.zf = s.status.zf ∧ st.sf = s.status.sf) →
      (next { s with regs := s.regs.set (regW w rd) v, status := st }).All P := by
    intro st v hv hrot
    obtain ⟨rv, hrv, hrvz, hs⟩ := setRegW_eq_set64_z w s rd v st
    exact hs ▸ hcont _ ⟨rv, st, hrv.trans hv, fun hw => (hrvz hw).trans (by rw [hv]), hrot, rfl⟩
  rw [directive_interp_insW]
  by_cases hk0 : k = 0
  · subst hk0
    have h0 := finish s.status a (ShiftKind.eval_zero sk a).symm (fun _ => ⟨rfl, rfl, rfl⟩)
    cases sk <;>
      simpa only [ShiftKind.toOp, Operation.interp, RegOrMem.interp,
        MachineData.set, MachineData.setReg, reg64s_get_regW, hk p, beq_self_eq_true, ↓reduceIte,
        Effects.All]
        using h0
  · have hk0' : (k == 0) = false := beq_false_of_ne hk0
    cases sk <;>
      simp only [ShiftKind.toOp, Operation.interp, RegOrMem.interp,
        MachineData.set, MachineData.setReg, reg64s_get_regW, hk p, hk0', Bool.false_eq_true,
        ↓reduceIte, hk_lt, Effects.All] <;>
      (try intro _af) <;>
      (try refine effects_all_ite_undefined _ _ _ _ fun _of => ?_) <;>
      exact finish _ _ rfl (by
        first | exact fun h => False.elim (Bool.false_ne_true h) | exact fun _ => ⟨rfl, rfl, rfl⟩)

private theorem fallsTo_shiftW (w : Width) (sk : ShiftKind) (s : MachineData) (rd : Reg64)
    (ce : ShiftCountExpr) (k : Nat) (hk_lt : k < w.bits)
    (hk : ∀ [Labels] (p : Std.Rco Int64), ce.interpMasked s p w = k) :
    Directive.FallsTo (insW w (sk.toOp (.reg (regW w rd)) ce)) s (fun s' =>
      ∃ rv status, rv.setWidth w.bits = sk.eval ((s.regs.get64 rd).setWidth w.bits) k ∧
        (sk.isRot = true → status.pf = s.status.pf ∧ status.zf = s.status.zf ∧
          status.sf = s.status.sf) ∧
        s' = { s with regs := s.regs.set64 rd rv, status }) := by
  intro _ _ _ _ _ hcont
  exact fallsTo_shiftW_z w sk s rd ce k hk_lt hk _ _ _ _ fun s' ⟨rv, st, h1, _, hrot, h2⟩ =>
    hcont s' ⟨rv, st, h1, hrot, h2⟩

private theorem cl_interpMasked_of_eq (w : Width) (s : MachineData) (vb : BitVec w.bits)
    (hmod : (s.regs.get64 .rcx).toNat % 2 ^ 8 = vb.toNat % w.bits)
    (hw_lt : w = .W8 ∨ w = .W16 → (s.regs.get64 .rcx).toNat % 2 ^ 8 < w.bits) :
    ∀ [Labels] (p : Std.Rco Int64), ShiftCountExpr.cl.interpMasked s p w = vb.toNat % w.bits := by
  intro _ p
  have h5 : (31 : Nat) = 2 ^ 5 - 1 := rfl
  have h6 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  dsimp only [Reg64s.get64, Width.bits] at hmod hw_lt
  cases w with
  | W8 =>
    have h := hw_lt (Or.inl rfl)
    simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, BitVec.take,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Width.bits, h5, Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (by decide))]; exact hmod
  | W16 =>
    have h := hw_lt (Or.inr rfl)
    simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, BitVec.take,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Width.bits, h5, Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (by decide))]; exact hmod
  | W32 =>
    dsimp only [Reg64s.get64, Width.bits] at hmod
    simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, BitVec.take,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Width.bits, h5, Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 5 ∣ 2 ^ 8), show (2 ^ 5 : Nat) = 32 from rfl,
      ← Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 8), hmod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  | W64 =>
    dsimp only [Reg64s.get64, Width.bits] at hmod
    simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, BitVec.take,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Width.bits, h6, Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), show (2 ^ 6 : Nat) = 64 from rfl,
      ← Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 8), hmod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

private theorem wp_shiftMaskRcx [Host] {E : Int64 → MachineData → Prop}
    (w : Width) (s : MachineData) (regs0 : Reg64s) {rcxVal : BitVec 64} {vb : BitVec w.bits}
    (hget : regs0.get64 .rcx = rcxVal) (hvb : rcxVal.setWidth w.bits = vb) :
    _root_.Program.wp (shiftMaskRcx w) (fun s' => ∃ rcxM stM,
      (∀ [Labels] (p : Std.Rco Int64), ShiftCountExpr.cl.interpMasked s' p w = vb.toNat % w.bits) ∧
      (w = .W32 ∨ w = .W64 → stM.pf = s.status.pf ∧ stM.zf = s.status.zf ∧ stM.sf = s.status.sf) ∧
      s' = { s with regs := regs0.set64 .rcx rcxM, status := stM }) E { s with regs := regs0 } := by
  have hlt : ∀ {m : Nat} (hm : m = 3 ∨ m = 4),
      Directive.FallsTo (ins32 (.and (.reg (d .rcx)) (.imm (.int64 (Int64.ofInt (2 ^ m - 1))))))
        { s with regs := regs0 } (fun s' => ∃ st',
          (s'.regs.get64 .rcx).toNat = rcxVal.toNat % 2 ^ m ∧
          s' = { s with regs := regs0.set64 .rcx (s'.regs.get64 .rcx), status := st' }) := by
    intro m hm _ _ _ _ _ hk
    rcases hm with rfl | rfl <;>
      (simp only [t_step_simp, ConstExpr.interp!, Effects.All, Reg64s.set, hget];
       intro _; refine hk _ ⟨_, ?_, rfl⟩)
    · have h7 : (Int64.toBitVec (Int64.ofInt (2 ^ 3 - 1))).truncate Width.W32.bits = 7#32 := by decide
      rw [h7, BitVec.zeroExtend_eq_setWidth, Reg64s.get64_set64_same, BitVec.toNat_setWidth, BitVec.toNat_and,
        show (7#32 : BitVec 32).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
      simp only [Width.bits]
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 3 ∣ 2 ^ 32),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 3 ≤ 2 ^ 64))]
    · have h15 : (Int64.toBitVec (Int64.ofInt (2 ^ 4 - 1))).truncate Width.W32.bits = 15#32 := by decide
      rw [h15, BitVec.zeroExtend_eq_setWidth, Reg64s.get64_set64_same, BitVec.toNat_setWidth, BitVec.toNat_and,
        show (15#32 : BitVec 32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
      simp only [Width.bits]
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 4 ∣ 2 ^ 32),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 4 ≤ 2 ^ 64))]
  have hvb_nat := congrArg BitVec.toNat hvb
  simp only [BitVec.toNat_setWidth, Width.bits] at hvb_nat
  have hrcx0 : regs0.rcx.toBitVec = rcxVal := hget
  have hregs_eq : regs0 = regs0.set64 .rcx rcxVal := reg64s_ext fun r => by
    by_cases hr : r = .rcx
    · rw [hr, Reg64s.get64_set64_same, hget]
    · rw [Reg64s.get64_set64_of_ne _ .rcx r _ (Ne.symm hr)]
  cases w with
  | W32 =>
    simp only [shiftMaskRcx]; refine _root_.Program.wp_nil ⟨rcxVal, s.status, ?_, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
    · intro _ p
      have h5 : (31 : Nat) = 2 ^ 5 - 1 := rfl
      simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, BitVec.take,
        BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hrcx0, Width.bits, h5, Nat.and_two_pow_sub_one_eq_mod]
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 5 ∣ 2 ^ 8), show (2 ^ 5 : Nat) = 32 from rfl,
        ← hvb_nat, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 32)]
    · exact congrArg (fun rg => { s with regs := rg }) hregs_eq
  | W64 =>
    simp only [shiftMaskRcx]; refine _root_.Program.wp_nil ⟨rcxVal, s.status, ?_, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
    · intro _ p
      have h6 : (63 : Nat) = 2 ^ 6 - 1 := rfl
      simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, BitVec.take,
        BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hrcx0, Width.bits, h6, Nat.and_two_pow_sub_one_eq_mod]
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), show (2 ^ 6 : Nat) = 64 from rfl,
        ← hvb_nat, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 64)]
    · exact congrArg (fun rg => { s with regs := rg }) hregs_eq
  | W8 =>
    simp only [shiftMaskRcx]
    refine Program.wp.mono (Directive.FallsTo.wp (hlt (Or.inl rfl))) ?_
    rintro s' ⟨st', hnat, hs'⟩
    have hlt8 : (s'.regs.get64 .rcx).toNat < 8 := hnat ▸ Nat.mod_lt _ (by decide)
    have hmod8 : (s'.regs.get64 .rcx).toNat % 2 ^ 8 = vb.toNat % 8 := by
      rw [hnat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
        ← hvb_nat, Nat.mod_mod_of_dvd _ (by decide)]
    refine ⟨s'.regs.get64 .rcx, st', cl_interpMasked_of_eq .W8 s' vb hmod8
        (fun _ => by rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt8 (by decide))]; exact hlt8), ?_, ?_⟩
    · intro h; rcases h with h | h <;> cases h
    · rw [hs']; dsimp only; rw [Reg64s.get64_set64_same]
  | W16 =>
    simp only [shiftMaskRcx]
    refine Program.wp.mono (Directive.FallsTo.wp (hlt (Or.inr rfl))) ?_
    rintro s' ⟨st', hnat, hs'⟩
    have hlt16 : (s'.regs.get64 .rcx).toNat < 16 := hnat ▸ Nat.mod_lt _ (by decide)
    have hmod16 : (s'.regs.get64 .rcx).toNat % 2 ^ 8 = vb.toNat % 16 := by
      rw [hnat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
        ← hvb_nat, Nat.mod_mod_of_dvd _ (by decide)]
    refine ⟨s'.regs.get64 .rcx, st', cl_interpMasked_of_eq .W16 s' vb hmod16
        (fun _ => by rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt16 (by decide))]; exact hlt16), ?_, ?_⟩
    · intro h; rcases h with h | h <;> cases h
    · rw [hs']; dsimp only; rw [Reg64s.get64_set64_same]

private theorem rotateRight_sub_eq_rotateLeft {n : Nat} (a : BitVec n) {k : Nat}
    (hk0 : 0 < k) (hk : k < n) :
    a.rotateRight (n - k) = a.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and,
    Nat.mod_eq_of_lt (show n - k < n by omega), Nat.mod_eq_of_lt hk,
    show n - (n - k) = k from by omega]

private theorem fallsTo_bmi2ShiftW_z (w : Width) (hw : w = .W32 ∨ w = .W64) (sk : ShiftKind)
    {bmiOp : Reg w → RegOrMem w → Reg w → Operation w} (hbmi : sk.toBmi2Op? = some bmiOp)
    (s : MachineData) (rd ra rb : Reg64) :
    Directive.FallsTo (insW w (bmiOp (regW w rd) (.reg (regW w ra)) (regW w rb))) s (fun s' =>
      ∃ rv, rv.setWidth w.bits = sk.eval ((s.regs.get64 ra).setWidth w.bits)
          (((s.regs.get64 rb).setWidth w.bits).toNat % w.bits) ∧
        (w = .W32 → rv = (sk.eval ((s.regs.get64 ra).setWidth w.bits)
          (((s.regs.get64 rb).setWidth w.bits).toNat % w.bits)).setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv }) := by
  intro _ _ _ _ _ hcont
  have h5 : (31 : Nat) = 2 ^ 5 - 1 := rfl
  have h6 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  have hm32 : ∀ n : Nat, n &&& 31 = n % 32 := fun n => by
    rw [h5, Nat.and_two_pow_sub_one_eq_mod]
  have hm64 : ∀ n : Nat, n &&& 63 = n % 64 := fun n => by
    rw [h6, Nat.and_two_pow_sub_one_eq_mod]
  cases sk <;> simp only [ShiftKind.toBmi2Op?, Option.some.injEq, reduceCtorEq] at hbmi
  all_goals
    subst hbmi; rcases hw with rfl | rfl
    · simp only [insW, regW, t_step_simp, MachineData.setReg, Reg64s.set]
      refine hcont _ ⟨_, ?_, ?_, rfl⟩
      · simp only [Width.bits, ShiftKind.eval, show (32 - 1 : Nat) = 31 from rfl,
          BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
          BitVec.setWidth_eq, hm32]; try rfl
      · intro _; simp only [Width.bits, ShiftKind.eval, show (32 - 1 : Nat) = 31 from rfl,
          BitVec.zeroExtend_eq_setWidth, hm32]; try rfl
    · simp only [insW, regW, t_step_simp, MachineData.setReg, Reg64s.set]
      refine hcont _ ⟨_, ?_, (fun h => by cases h), rfl⟩
      simp only [Width.bits, ShiftKind.eval, show (64 - 1 : Nat) = 63 from rfl,
        BitVec.setWidth_eq, hm64]; try rfl

private theorem fallsTo_bmi2ShiftW (w : Width) (hw : w = .W32 ∨ w = .W64) (sk : ShiftKind)
    {bmiOp : Reg w → RegOrMem w → Reg w → Operation w} (hbmi : sk.toBmi2Op? = some bmiOp)
    (s : MachineData) (rd ra rb : Reg64) :
    Directive.FallsTo (insW w (bmiOp (regW w rd) (.reg (regW w ra)) (regW w rb))) s (fun s' =>
      ∃ rv, rv.setWidth w.bits = sk.eval ((s.regs.get64 ra).setWidth w.bits)
          (((s.regs.get64 rb).setWidth w.bits).toNat % w.bits) ∧
        s' = { s with regs := s.regs.set64 rd rv }) := by
  intro _ _ _ _ _ hcont
  exact fallsTo_bmi2ShiftW_z w hw sk hbmi s rd ra rb _ _ _ _ fun s' ⟨rv, h1, _, h2⟩ =>
    hcont s' ⟨rv, h1, h2⟩

private theorem fallsTo_rorxW_z (w : Width) (hw : w = .W32 ∨ w = .W64)
    (s : MachineData) (rd ra : Reg64) (cnt : Nat) (hcnt : cnt < w.bits) :
    Directive.FallsTo (insW w (.rorx (regW w rd) (.reg (regW w ra)) (.int64 (Int64.ofNat cnt)))) s
      (fun s' =>
        ∃ rv, rv.setWidth w.bits = ((s.regs.get64 ra).setWidth w.bits).rotateRight cnt ∧
          (w = .W32 → rv = (((s.regs.get64 ra).setWidth w.bits).rotateRight cnt).setWidth 64) ∧
          s' = { s with regs := s.regs.set64 rd rv }) := by
  intro _ _ _ _ _ hcont
  have h5 : (31 : Nat) = 2 ^ 5 - 1 := rfl
  have h6 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  have h256 : cnt < 256 := by rcases hw with rfl | rfl <;> simp only [Width.bits] at hcnt <;> omega
  have htk : ((Int64.ofNat cnt).toBitVec.take 8).toNat = cnt := by
    simp only [BitVec.take, BitVec.extractLsb'_toNat, Int64.ofNat, Int64.toBitVec,
      BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans h256 (by decide)), Nat.mod_eq_of_lt h256]
  rcases hw with rfl | rfl <;>
    simp only [insW, regW, t_step_simp, MachineData.setReg, Reg64s.set,
      Width.bits, ConstExpr.interp!, htk] at hcnt ⊢
  · rw [show (32 - 1 : Nat) = 31 from rfl, h5, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 5 : Nat) = 32 from rfl, Nat.mod_eq_of_lt hcnt]
    exact hcont _ ⟨_, by simp, (fun _ => by simp), rfl⟩
  · rw [show (64 - 1 : Nat) = 63 from rfl, h6, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 6 : Nat) = 64 from rfl, Nat.mod_eq_of_lt hcnt]
    exact hcont _ ⟨_, by simp, (fun h => by cases h), rfl⟩

private theorem fallsTo_rorxW (w : Width) (hw : w = .W32 ∨ w = .W64)
    (s : MachineData) (rd ra : Reg64) (cnt : Nat) (hcnt : cnt < w.bits) :
    Directive.FallsTo (insW w (.rorx (regW w rd) (.reg (regW w ra)) (.int64 (Int64.ofNat cnt)))) s
      (fun s' =>
        ∃ rv, rv.setWidth w.bits = ((s.regs.get64 ra).setWidth w.bits).rotateRight cnt ∧
          s' = { s with regs := s.regs.set64 rd rv }) := by
  intro _ _ _ _ _ hcont
  exact fallsTo_rorxW_z w hw s rd ra cnt hcnt _ _ _ _ fun s' ⟨rv, h1, _, h2⟩ =>
    hcont s' ⟨rv, h1, h2⟩

private theorem eq_w32_or_w64_of_wide {w : Width} {b : Bool}
    (h : ((w == .W32 || w == .W64) && b) = true) : w = .W32 ∨ w = .W64 := by
  cases w <;> simp at h ⊢

private theorem opShift_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (sk : ShiftKind) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hz32 : z32 = true → w = .W32 ∧ match pb with
      | .imm cb => cb.toNat % 32 ≠ 0 | .gpr _ => true | _ => False)
    (hc : opShiftIns w sk pa pb rd = some (c, clob))
    (_hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpPostZ z32 w rd (sk.eval va (vb.toNat % w.bits)) clob s) E s := by
  cases pb with
  | vec _ => simp [opShiftIns] at hc
  | imm cb =>
    rcases hpb with rfl; dsimp only [opShiftIns] at hc
    by_cases hcnt : (cb.toNat % w.bits == 0) = true
    · simp only [hcnt, ↓reduceIte] at hc
      have hnz : z32 = false := by
        cases hb : z32
        · rfl
        · have ⟨hw, hne⟩ := hz32 hb; subst hw; exact absurd (beq_iff_eq.1 hcnt) hne
      subst hnz
      rw [beq_iff_eq.1 hcnt, sk.eval_zero]
      exact Program.wp.mono (opCopyBits_spec w hc hpa) fun _ h => ⟨h, fun h0 => by cases h0⟩
    · have hcnt_ne : cb.toNat % w.bits ≠ 0 := fun h => hcnt ((beq_iff_eq).2 h)
      have hcnt_pos : 0 < cb.toNat % w.bits := Nat.pos_of_ne_zero hcnt_ne
      have hcnt_lt : cb.toNat % w.bits < w.bits := Nat.mod_lt _ (width_bits_pos w)
      simp only [hcnt, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases hbmi : ((w == .W32 || w == .W64) && sk.isRot) = true
      · simp only [hbmi, ↓reduceIte] at hc
        have hw := eq_w32_or_w64_of_wide hbmi
        have hrot : sk.isRot = true := (Bool.and_eq_true .. |>.mp hbmi).2
        have hrot_eq : va.rotateRight (if sk == .rotl then w.bits - cb.toNat % w.bits
            else cb.toNat % w.bits) = sk.eval va (cb.toNat % w.bits) := by
          cases sk <;> simp [ShiftKind.isRot] at hrot
          · simp only [beq_self_eq_true, ↓reduceIte, ShiftKind.eval]
            exact rotateRight_sub_eq_rotateLeft va hcnt_pos hcnt_lt
          · rfl
        have hrot_lt : (if sk == .rotl then w.bits - cb.toNat % w.bits
            else cb.toNat % w.bits) < w.bits := by
          split <;> omega
        cases pa with
        | vec _ => cases hc
        | gpr ra =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_rorxW_z w hw s rd ra _ hrot_lt)) ?_
          rintro s' ⟨rv, hrv, hrvz, rfl⟩
          have hev : rv.setWidth w.bits = sk.eval va (cb.toNat % w.bits) := by
            rw [hrv, (GprHolds.bits_iff w _ _).1 hpa, hrot_eq]
          exact OpPostZ.of_set64 hev
            (fun _ hw32 => by rw [hrvz hw32, (GprHolds.bits_iff w _ _).1 hpa, hrot_eq])
            (updFlags_of_status_eq rfl _)
        | imm ca =>
          rcases hpa with rfl
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) ?_
          rintro s' rfl
          exact OpPostZ.of_set64 (setWidth_64_setWidth w _) (fun _ _ => rfl)
            (updFlags_of_status_eq rfl _)
      · simp only [hbmi, Bool.false_eq_true, ↓reduceIte] at hc
        have hfallback : (do
            let setup ← match pa with
              | .gpr ra => some (if ra == rd then [] else [movWI w rd ra])
              | .imm ca => some [moviI rd (ca.setWidth 64)]
              | .vec _ => none
            let clob := if sk.isRot then maskCF ||| maskOF else maskAll
            some (setup ++
              [x64InsI w (sk.toOp (.reg (regW w rd))
                (.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))))], clob)) =
            some (c, clob) →
            _root_.Program.wp (emitClean c)
              (OpPostZ z32 w rd (sk.eval va (cb.toNat % w.bits)) clob s) E s := by
          intro hfb
          have hsetup : ∃ seq : List Instr, c = seq ++ [x64InsI w (sk.toOp (.reg (regW w rd))
              (.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))))] ∧
              clob = (if sk.isRot then maskCF ||| maskOF else maskAll) ∧
              _root_.Program.wp (emitClean seq) (fun s1 => (s1.regs.get64 rd).setWidth w.bits = va ∧
                (∀ r, r ≠ rd → s1.regs.get64 r = s.regs.get64 r) ∧
                s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧ s1.status = s.status) E s := by
            cases pa with
            | vec _ => cases hfb
            | gpr ra =>
              rcases hfb with ⟨rfl, rfl⟩
              exact ⟨_, rfl, rfl, by
                simpa [apply_ite emitClean, emitClean_cons, emitClean_nil, movW, movWI] using
                  wp_optMovW w s rd ra (GprHolds.bits_iff w _ _ |>.1 hpa)⟩
            | imm ca =>
              rcases hpa with rfl
              rcases hfb with ⟨rfl, rfl⟩
              refine ⟨_, rfl, rfl, ?_⟩
              simp only [emitClean_cons, emitClean_nil]
              refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64))) ?_
              rintro s1 rfl
              exact ⟨by simp [setWidth_64_setWidth],
                fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, rfl, rfl, rfl⟩
          rcases hsetup with ⟨seq, rfl, rfl, hwp⟩
          simp only [emitClean_append, emitClean_cons, emitClean_nil]
          refine Program.wp.append hwp ?_; rintro s1 ⟨hrd1, hfr1, hm1, hz1, hst1⟩
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_shiftW_z w sk s1 rd
            (.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))) (cb.toNat % w.bits)
            hcnt_lt (fun p => shiftMask_imm_eq w cb p s1))) ?_
          rintro s2 ⟨rv, st, hrv, hrvz, hrot, rfl⟩
          refine OpPostZ.of_regFrame (by rw [Reg64s.get64_set64_same, hrv, hrd1])
            (fun _ hw32 => by rw [Reg64s.get64_set64_same, hrvz hw32, hrd1]) hm1
            ((X64RegFrame.append_scratch (s := s) (s' := s1) (rd := rd)
              fun r hr _ => hfr1 r hr).set64 List.mem_cons_self rv st) hz1 ?_
          by_cases hr : sk.isRot = true
          · simp only [hr, ↓reduceIte]; obtain ⟨h1, h2, h3⟩ := hrot hr
            exact updFlags_maskCF_OF (h1.trans (congrArg StatusFlags.pf hst1))
              (h2.trans (congrArg StatusFlags.zf hst1)) (h3.trans (congrArg StatusFlags.sf hst1))
          · simp only [hr, Bool.false_eq_true, ↓reduceIte]; exact updFlags_maskAll _ _
        by_cases hshl : ((w == .W32 || w == .W64) && sk == .shl) = true
        · simp only [hshl, ↓reduceIte] at hc
          have hw := eq_w32_or_w64_of_wide hshl
          have hsk : sk = .shl := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hshl).2
          subst hsk
          cases pa with
          | vec _ | imm _ => exact hfallback hc
          | gpr ra =>
            cases hsc : AddrScale.ofShift? (cb.toNat % w.bits) with
            | none => rw [hsc] at hc; exact hfallback hc
            | some sc =>
              rw [hsc] at hc; dsimp only at hc
              by_cases hne : (ra != rd && ra != .rsp) = true
              · simp only [hne, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨rfl, rfl⟩
                simp only [emitClean_cons, emitClean_nil]
                have hsh : sc.shift = cb.toNat % w.bits := by
                  rcases hn : cb.toNat % w.bits with _ | _ | _ | _ | k <;>
                    rw [hn] at hsc <;> simp [AddrScale.ofShift?] at hsc <;> subst hsc <;> rfl
                have hz0 : (0 : Int64).toBitVec = 0#64 := rfl
                have hz : (0 : Int64).toBitVec.setWidth w.bits = 0#w.bits := by
                  rw [hz0, BitVec.setWidth_zero]
                have hra : (s.regs.get64 ra).setWidth w.bits = va :=
                  (GprHolds.bits_iff w _ _).1 hpa
                refine Program.wp.mono
                  (Directive.FallsTo.wp (fallsTo_leaIdx_z w hw s rd ra sc 0)) ?_
                rintro s' ⟨rv, hrv, hrvz, rfl⟩
                exact OpPostZ.of_set64
                  (by rw [hrv, hz, BitVec.add_zero, hra, hsh]; rfl)
                  (fun _ hw32 => by rw [hrvz hw32, hz, BitVec.add_zero, hra, hsh]; rfl)
                  (updFlags_of_status_eq rfl _)
              · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc
                exact hfallback hc
        · simp only [hshl, Bool.false_eq_true, ↓reduceIte] at hc
          exact hfallback hc
  | gpr rb =>
    dsimp only [opShiftIns] at hc
    have hvb : (s.regs.get64 rb).setWidth w.bits = vb := (GprHolds.bits_iff w _ _).1 hpb
    by_cases hbmi : ((w == .W32 || w == .W64) && !sk.isRot) = true
    · simp only [hbmi, ↓reduceIte] at hc
      have hw := eq_w32_or_w64_of_wide hbmi
      have hnrot : !sk.isRot = true := (Bool.and_eq_true .. |>.mp hbmi).2
      obtain ⟨bmiOp, hbmiOp⟩ : ∃ bmiOp, sk.toBmi2Op? = some bmiOp := by
        cases sk <;> simp [ShiftKind.isRot] at hnrot <;> exact ⟨_, rfl⟩
      rw [hbmiOp] at hc
      cases pa with
      | vec _ => simp at hc
      | gpr ra =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono
          (Directive.FallsTo.wp (fallsTo_bmi2ShiftW_z w hw sk hbmiOp s rd ra rb)) ?_
        rintro s' ⟨rv, hrv, hrvz, rfl⟩
        have hev : rv.setWidth w.bits = sk.eval va (vb.toNat % w.bits) := by
          rw [hrv, (GprHolds.bits_iff w _ _).1 hpa, hvb]
        exact OpPostZ.of_set64 hev
          (fun _ hw32 => by rw [hrvz hw32, (GprHolds.bits_iff w _ _).1 hpa, hvb])
          (updFlags_of_status_eq rfl _)
      | imm ca =>
        rcases hpa with rfl
        simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        have hrb_ne := (ne_of_not_mem_x64Scratch (hargs rb (by simp [PArg.gprs]))).2
        refine Program.wp.cons
          (Directive.FallsTo.wp (fallsTo_moviD s .r11 (ca.setWidth 64))) ?_
        rintro s1 rfl
        refine Program.wp.mono
          (Directive.FallsTo.wp (fallsTo_bmi2ShiftW_z w hw sk hbmiOp _ rd .r11 rb)) ?_
        rintro s2 ⟨rv, hrv, hrvz, rfl⟩
        have hev : rv.setWidth w.bits = sk.eval ca (vb.toNat % w.bits) := by
          rw [hrv, Reg64s.get64_set64_same, setWidth_64_setWidth,
            Reg64s.get64_set64_of_ne _ .r11 rb _ hrb_ne.symm, hvb]
        exact OpPostZ.of_regFrame (by rw [Reg64s.get64_set64_same, hev])
          (fun _ hw32 => by
            rw [Reg64s.get64_set64_same, hrvz hw32, Reg64s.get64_set64_same, setWidth_64_setWidth,
              Reg64s.get64_set64_of_ne _ .r11 rb _ hrb_ne.symm, hvb])
          rfl
          (((X64RegFrame.of_set64 s .r11 (ca.setWidth 64) s.status).mono
            (by simp [x64Scratch])).set64 List.mem_cons_self rv s.status)
          rfl (updFlags_of_status_eq rfl _)
    · simp only [hbmi, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at hc
      rcases Option.bind_eq_some_iff.mp hc with ⟨d1, hd1, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_argToBits s .r11 hd1 hpa)) ?_
      rintro s1 ⟨rv11, hrv11, rfl⟩
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movD _ .r10 .rcx)) ?_; rintro s2 rfl
      let s2' : MachineData :=
        { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 (s.regs.get64 .rcx) }
      have hfr2 : X64RegFrame s s2' (.rcx :: rd :: x64Scratch) :=
        ((X64RegFrame.of_set64 s .r11 rv11 s.status).mono (by simp [x64Scratch])).set64
          (by simp [x64Scratch]) _ s.status
      have h10_2 : s2'.regs.get64 .r10 = s.regs.get64 .rcx := by simp [s2']
      have h11_2 : s2'.regs.get64 .r11 = rv11 := by simp [s2']
      have hrcx_step : _root_.Program.wp (if rb == .rcx then [] else [movW w .rcx rb])
          (fun s3 => ∃ rcxVal, rcxVal.setWidth w.bits = vb ∧
            s3.regs.get64 .r11 = rv11 ∧ s3.regs.get64 .r10 = s.regs.get64 .rcx ∧
            s3.regs.get64 .rcx = rcxVal ∧ X64RegFrame s s3 (.rcx :: rd :: x64Scratch) ∧
            s3.dmem = s.dmem ∧ s3.zmms = s.zmms ∧ s3.status = s.status) E s2' := by
        by_cases hrc : rb == .rcx
        · have heq := (beq_reg64_iff rb .rcx).1 hrc; subst heq; simp only [hrc, ↓reduceIte]
          exact _root_.Program.wp_nil
            ⟨s.regs.get64 .rcx, hvb, h11_2, h10_2, by simp [s2'], hfr2, rfl, rfl, rfl⟩
        · simp only [hrc, Bool.false_eq_true, ↓reduceIte]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w s2' .rcx rb)) ?_
          rintro s3 rfl
          have hrb_ne := ne_of_not_mem_x64Scratch (hargs rb (by simp [PArg.gprs]))
          exact ⟨movWVal w (s2'.regs.get64 rb),
            by rw [setWidth_movWVal]; simp [s2', hrb_ne.1.symm, hrb_ne.2.symm, hvb],
            by simp [h11_2], by simp [h10_2], rfl,
            hfr2.set64 List.mem_cons_self _ s2'.status, rfl, rfl, rfl⟩
      simp only [List.append_eq, List.nil_append, List.append_assoc]
      refine Program.wp.append hrcx_step ?_
      rintro s3 ⟨rcxVal, hrcxVal, h11_3, h10_3, hrcx3, hfr3, hm3, hz3, hst3⟩
      refine Program.wp.append (wp_shiftMaskRcx w s3 s3.regs hrcx3 hrcxVal) ?_
      rintro _ ⟨rcxM, stM, hcl, hstM, rfl⟩
      have hfr4 := hfr3.set64 List.mem_cons_self rcxM stM
      refine Program.wp.cons
        (Directive.FallsTo.wp (fallsTo_shiftW w sk _ .r11 .cl (vb.toNat % w.bits)
          (Nat.mod_lt _ (width_bits_pos w)) hcl)) ?_
      rintro _ ⟨rv11', st5, hrv11', hrot5, rfl⟩
      have hfr5 := hfr4.set64 (w := .r11) (by simp [x64Scratch]) rv11' st5
      have hres11 : rv11'.setWidth w.bits = sk.eval va (vb.toNat % w.bits) := by
        rw [hrv11']; simp [h11_3, hrv11]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movD _ .rcx .r10)) ?_; rintro _ rfl
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w _ rd .r11)) ?_; rintro _ rfl
      refine OpPostZ.of_regFrame
        (by rw [Reg64s.get64_set64_same, setWidth_movWVal]; simp [hres11])
        (fun _ hw32 => by subst hw32; dsimp only [movWVal]; simp [hres11])
        hm3 (((hfr5.set64 List.mem_cons_self _ st5).restore_reg fun _ => by
          rw [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ .r11 .r10 _ (by decide),
            Reg64s.get64_set64_of_ne _ .rcx .r10 _ (by decide), h10_3]).set64
          List.mem_cons_self _ _) hz3 ?_
      by_cases hw32 : w = .W8 ∨ w = .W16
      · rw [show (if w == .W8 || w == .W16 then maskAll
            else if sk.isRot then maskCF ||| maskOF else maskAll) = maskAll by
          rcases hw32 with rfl | rfl <;> rfl]
        exact updFlags_maskAll _ _
      · have hw32' : w = .W32 ∨ w = .W64 := by cases w <;> simp at hw32 ⊢
        simp only [show (w == .W8 || w == .W16) = false by rcases hw32' with rfl | rfl <;> rfl,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hrot : sk.isRot = true
        · simp only [hrot, ↓reduceIte]
          obtain ⟨p1, z1, s1⟩ := hrot5 hrot; obtain ⟨p0, z0, s0⟩ := hstM hw32'
          exact updFlags_maskCF_OF (p1.trans (p0.trans (congrArg StatusFlags.pf hst3)))
            (z1.trans (z0.trans (congrArg StatusFlags.zf hst3)))
            (s1.trans (s0.trans (congrArg StatusFlags.sf hst3)))
        · simp only [hrot, Bool.false_eq_true, ↓reduceIte]; exact updFlags_maskAll _ _

theorem opShift_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (sk : ShiftKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hc : opShiftIns w sk pa pb rd = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpPost1 (.bits w.bits) rd (sk.eval va (vb.toNat % w.bits)) clob s) E s :=
  Program.wp.mono (opShift_z false w sk (fun h => by cases h) hc hrd hargs hpa hpb) fun _ h => h.1

theorem opShift_zero32_spec [Host] {E : Int64 → MachineData → Prop} (sk : ShiftKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec 32} {s : MachineData}
    (hz : match pb with | .imm cb => cb.toNat % 32 ≠ 0 | .gpr _ => true | _ => False)
    (hc : opShiftIns .W32 sk pa pb rd = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits 32) pa va)
    (hpb : x64Mach.PArgHolds s (.bits 32) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpPostZ true .W32 rd (sk.eval va (vb.toNat % 32)) clob s) E s :=
  opShift_z true .W32 sk (fun _ => ⟨rfl, by cases pb <;> exact hz⟩) hc hrd hargs hpa hpb

/-! ## 4. `opFunnel_spec` (`fshl`/`fshr` via `shld`/`shrd` on `.W32`/`.W64`) -/

private theorem drop_append_shl_eq (n : Nat) (a b : BitVec n) (k : Nat) :
    (((a.append b) <<< k).drop n).setWidth n = ((a ++ b) <<< k).extractLsb' n n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, BitVec.drop,
    BitVec.getLsbD_extractLsb', show i < (n + n - n) by omega, BitVec.getLsbD_shiftLeft]; rfl

private theorem take_append_shr_eq (n : Nat) (b a : BitVec n) (k : Nat) :
    (((b.append a) >>> k).take n).setWidth n = ((b ++ a) >>> k).extractLsb' 0 n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, Bool.true_and, BitVec.take,
    BitVec.getLsbD_extractLsb', Nat.zero_add, decide_eq_true hi, BitVec.getLsbD_ushiftRight]; rfl

private theorem extractLsb'_hi_append (n : Nat) (a b : BitVec n) :
    ((a ++ b) <<< 0).extractLsb' n n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.shiftLeft_zero, BitVec.getLsbD_append]
  rw [decide_eq_true hi, Bool.true_and]; split <;> first | omega | simp [Nat.add_sub_cancel_left]

private theorem extractLsb'_lo_append (n : Nat) (b a : BitVec n) :
    ((b ++ a) >>> 0).extractLsb' 0 n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_append, hi]

private theorem fallsTo_funnelW (w : Width) (_hw : w = .W32 ∨ w = .W64) (isRight : Bool)
    (s : MachineData) (ce : ShiftCountExpr) (k : Nat) (hk_lt : k < w.bits)
    (hk : ∀ [Labels] (p : Std.Rco Int64), ce.interpMasked s p w = k) :
    Directive.FallsTo (insW w (if isRight then .shrd (.reg (regW w .r11)) (regW w .r10) ce
      else .shld (.reg (regW w .r11)) (regW w .r10) ce)) s (fun s' => ∃ rv status,
      (let va := (s.regs.get64 .r11).setWidth w.bits
       let vb := (s.regs.get64 .r10).setWidth w.bits
       rv.setWidth w.bits = if isRight then ((vb ++ va) >>> k).extractLsb' 0 w.bits
         else ((va ++ vb) <<< k).extractLsb' w.bits w.bits) ∧
      s' = { s with regs := s.regs.set64 .r11 rv, status }) := by
  intro _ p next _ P hcont
  let va : BitVec w.bits := (s.regs.get64 .r11).setWidth w.bits
  let vb : BitVec w.bits := (s.regs.get64 .r10).setWidth w.bits
  have hle : ¬ (w.bits < k) := Nat.not_lt.2 (Nat.le_of_lt hk_lt)
  have finish : ∀ (st : StatusFlags) (v : BitVec w.bits),
      v = (if isRight then ((vb ++ va) >>> k).extractLsb' 0 w.bits
           else ((va ++ vb) <<< k).extractLsb' w.bits w.bits) →
      (next { s with regs := s.regs.set (regW w .r11) v, status := st }).All P := by
    intro st v hv
    obtain ⟨rv, hrv, hs⟩ := setRegW_eq_set64 w s .r11 v st
    exact hs ▸ hcont _ ⟨rv, st, hrv.trans hv, rfl⟩
  rw [directive_interp_insW]
  by_cases hk0 : k = 0
  · subst hk0
    cases isRight <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Operation.interp, RegOrMem.interp, Reg.interp,
        MachineData.set, MachineData.setReg, reg64s_get_regW, hk p, beq_self_eq_true, Effects.All]
    · exact finish s.status va (extractLsb'_hi_append w.bits va vb).symm
    · exact finish s.status va (extractLsb'_lo_append w.bits vb va).symm
  · have hk0' : (k == 0) = false := beq_false_of_ne hk0
    cases isRight <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Operation.interp, RegOrMem.interp, Reg.interp,
        MachineData.set, MachineData.setReg, reg64s_get_regW, hk p, hk0', hle, Effects.All] <;>
      intro _af <;>
      refine effects_all_ite_undefined _ _ _ _ fun _of => ?_
    · exact finish _ _ (drop_append_shl_eq w.bits va vb k)
    · exact finish _ _ (take_append_shr_eq w.bits vb va k)

private theorem wp_xorSwap64 [Host] {E : Int64 → MachineData → Prop} (s : MachineData)
    (a b : Reg64) (hne : a ≠ b) {rest : List Directive} {Q : MachineData → Prop}
    (hk : ∀ st', _root_.Program.wp rest Q E
      { s with regs := (s.regs.set64 a (s.regs.get64 b)).set64 b (s.regs.get64 a), status := st' }) :
    _root_.Program.wp (ins (.xor (.reg (q a)) (.reg (q b))) ::
        ins (.xor (.reg (q b)) (.reg (q a))) :: ins (.xor (.reg (q a)) (.reg (q b))) :: rest) Q E s := by
  have xor1 : ∀ (st : MachineData) (x y : Reg64), Directive.FallsTo (ins (.xor (.reg (q x)) (.reg (q y)))) st fun st' =>
      ∃ s1, st' = { st with regs := st.regs.set64 x (st.regs.get64 x ^^^ st.regs.get64 y), status := s1 } := by
    intro st x y _ _ _ _ _ hkt; simp only [q, t_step_simp, Effects.All, Reg64s.set]; intro _; exact hkt _ ⟨_, rfl⟩
  refine Program.wp.cons (Directive.FallsTo.wp (xor1 s a b)) ?_; rintro s1 ⟨st1, rfl⟩
  refine Program.wp.cons (Directive.FallsTo.wp (xor1 _ b a)) ?_; rintro s2 ⟨st2, rfl⟩
  refine Program.wp.cons (Directive.FallsTo.wp (xor1 _ a b)) ?_; rintro s3 ⟨st3, rfl⟩; dsimp only
  refine Eq.mp (congrArg (fun rg => _root_.Program.wp rest Q E { s with regs := rg, status := st3 })
    (Reg64s.ext_get64 (regs' := (s.regs.set64 a (s.regs.get64 b)).set64 b (s.regs.get64 a))
      fun r => ?_)).symm (hk st3)
  simp only [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ a b _ hne, Reg64s.get64_set64_of_ne _ b a _ hne.symm]
  by_cases ha : r = a
  · rw [ha]; simp only [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ b a _ hne.symm]
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
    cases (s.regs.get64 a).getLsbD i <;> cases (s.regs.get64 b).getLsbD i <;> rfl
  · by_cases hb : r = b
    · rw [hb]; simp only [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ a b _ hne]
      apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
      cases (s.regs.get64 a).getLsbD i <;> cases (s.regs.get64 b).getLsbD i <;> rfl
    · simp only [Reg64s.get64_set64_of_ne _ a r _ (Ne.symm ha), Reg64s.get64_set64_of_ne _ b r _ (Ne.symm hb)]

theorem wp_argPair11_10 [Host] {E : Int64 → MachineData → Prop} (w : Width) (s : MachineData)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {va vb : BitVec w.bits} {d1 d2 : Instr}
    (hd1 : argToBitsI w .r11 pa = some d1) (hd2 : argToBitsI w .r10 pb = some d2)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va) (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hpb_sc : ∀ r ∈ pb.gprs, r ∉ x64Scratch) {rest : List Directive} {Q : MachineData → Prop}
    (hk : ∀ rv11 rv10, rv11.setWidth w.bits = va → rv10.setWidth w.bits = vb →
      _root_.Program.wp rest Q E { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 rv10 }) :
    _root_.Program.wp (.instr d1 :: .instr d2 :: rest) Q E s := by
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_argToBits s .r11 hd1 hpa)) ?_
  rintro s1 ⟨rv11, hrv11, rfl⟩
  have hpb1 := x64_pargHolds_bits_set64 .r11 rv11 s.status hpb
    fun r hr => (ne_of_not_mem_x64Scratch (hpb_sc r hr)).2
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_argToBits _ .r10 hd2 hpb1)) ?_
  rintro s2 ⟨rv10, hrv10, rfl⟩; exact hk rv11 rv10 hrv11 hrv10

private theorem opFunnel_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64)
    (isRight : Bool) {pa pb pc : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb vc : BitVec w.bits} {s : MachineData}
    (hz : z32 = true → w = .W32 ∧
      match pc with
      | .gpr _ => True
      | .imm cb => cb.toNat % 32 ≠ 0 ∨ (if isRight then pb else pa) ≠ .gpr rd
      | .vec _ => False)
    (hc : opFunnelIns w isRight pa pb pc rd = some (c, clob)) (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs ++ pc.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hpc : x64Mach.PArgHolds s (.bits w.bits) pc vc) :
    _root_.Program.wp (emitClean c) (OpPostZ z32 w rd
      (if isRight then ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits
       else ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits) clob s) E s := by
  have hd_h : x64Mach.PArgHolds s (.bits w.bits) (if isRight then pb else pa)
      (if isRight then vb else va) := by cases isRight <;> assumption
  have hs_h : x64Mach.PArgHolds s (.bits w.bits) (if isRight then pa else pb)
      (if isRight then va else vb) := by cases isRight <;> assumption
  have hs_sc : ∀ r ∈ (if isRight then pa else pb).gprs, r ∉ x64Scratch := fun r hr => by
    cases isRight <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr
    · exact hargs r (List.mem_append.2 (.inl (List.mem_append.2 (.inr hr))))
    · exact hargs r (List.mem_append.2 (.inl (List.mem_append.2 (.inl hr))))
  let want := if isRight then ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits
    else ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits
  have tail_wp : ∀ {rest : List Directive} {ce : ShiftCountExpr} {restoreRcx : Bool}
      {s2 : MachineData} {rv11 rv10 : BitVec 64}
      (hrv11 : rv11.setWidth w.bits = if isRight then vb else va)
      (hrv10 : rv10.setWidth w.bits = if isRight then va else vb)
      (h11 : s2.regs.get64 .r11 = rv11) (h10 : s2.regs.get64 .r10 = rv10)
      (hm : s2.dmem = s.dmem) (hz2 : s2.zmms = s.zmms)
      (hce : ∀ [Labels] (p : Std.Rco Int64), ce.interpMasked s2 p w = vc.toNat % w.bits)
      (hrest : rest = (if restoreRcx then [movD .rcx rd] else []) ++ [movW w rd .r11])
      (hfr2 : X64RegFrame s s2 (if restoreRcx then .rcx :: rd :: x64Scratch else rd :: x64Scratch))
      (hsav : restoreRcx = true → s2.regs.get64 rd = s.regs.get64 .rcx),
      _root_.Program.wp (insW w (if isRight then .shrd (.reg (regW w .r11)) (regW w .r10) ce
        else .shld (.reg (regW w .r11)) (regW w .r10) ce) :: rest)
        (OpPostZ z32 w rd want maskAll s) E s2 := by
    intro rest ce restoreRcx s2 rv11 rv10 hrv11 hrv10 h11 h10 hm hz2 hce hrest hfr2 hsav
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_funnelW w hw isRight s2 ce
      (vc.toNat % w.bits) (Nat.mod_lt _ (width_bits_pos w)) hce)) ?_
    rintro _ ⟨rv11', st3, hrv11', rfl⟩; subst hrest
    have hres11 : rv11'.setWidth w.bits = want := by
      rw [hrv11', h11, h10, hrv11, hrv10]; cases isRight <;> rfl
    have hmv : _root_.Program.wp (if restoreRcx then [movD .rcx rd] else []) (fun s4 =>
        (s4.regs.get64 .r11).setWidth w.bits = want ∧
        X64RegFrame s s4 (rd :: x64Scratch) ∧ s4.dmem = s.dmem ∧ s4.zmms = s.zmms)
        E { s2 with regs := s2.regs.set64 .r11 rv11', status := st3 } := by
      cases restoreRcx
      · simp only [Bool.false_eq_true, ↓reduceIte] at hfr2 ⊢
        exact _root_.Program.wp_nil ⟨by simp [hres11],
          hfr2.set64 (by simp [x64Scratch]) rv11' st3, hm, hz2⟩
      · simp only [↓reduceIte] at hfr2 ⊢
        have hfr3 : X64RegFrame s { s2 with regs := s2.regs.set64 .r11 rv11', status := st3 }
            (.rcx :: rd :: x64Scratch) := hfr2.set64 (by simp [x64Scratch]) rv11' st3
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movD _ .rcx rd)) ?_; rintro _ rfl
        have hrd_11 : rd ≠ .r11 := (ne_of_not_mem_x64Scratch hrd).2
        refine ⟨by simp [hres11], (hfr3.set64 List.mem_cons_self _ st3).restore_reg fun _ => ?_,
          hm, hz2⟩
        simp [hrd_11.symm, hsav rfl]
    refine Program.wp.append hmv ?_; rintro s4 ⟨h11_4, hfr4, hm4, hz4⟩
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w s4 rd .r11)) ?_; rintro _ rfl
    refine OpPostZ.of_regFrame (by rw [Reg64s.get64_set64_same, setWidth_movWVal, h11_4])
      (fun _ hw32 => by subst hw32; dsimp only [movWVal]; rw [Reg64s.get64_set64_same, h11_4])
      hm4 (hfr4.set64 List.mem_cons_self _ s4.status) hz4 (updFlags_maskAll _ _)
  cases pc with
  | vec _ => simp [opFunnelIns] at hc
  | imm cb =>
    rcases hpc with rfl; simp only [opFunnelIns] at hc
    by_cases hcnt : cb.toNat % w.bits == 0
    · simp only [hcnt, ↓reduceIte] at hc
      have hres : want = if isRight then vb else va := by
        dsimp only [want]; rw [beq_iff_eq.1 hcnt]; rcases hw with rfl | rfl <;> cases isRight <;>
          first | exact extractLsb'_hi_append _ va vb | exact extractLsb'_lo_append _ va vb
      change _root_.Program.wp (emitClean c) (OpPostZ z32 w rd want clob s) E s; rw [hres]
      cases z32
      · cases isRight <;>
          exact Program.wp.mono (opCopyBits_spec w hc (by assumption))
            fun _ h => ⟨h, fun h0 => by cases h0⟩
      · obtain ⟨rfl, hne⟩ := hz rfl
        have hne' : (if isRight then pb else pa) ≠ .gpr rd :=
          hne.resolve_left (fun h => h (beq_iff_eq.1 hcnt))
        cases isRight <;> exact opCopyBits_zero32_spec hne' hc (by assumption)
    · simp only [hcnt, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind] at hc
      rcases Option.bind_eq_some_iff.mp hc with ⟨dDst, hd1, h1⟩
      rcases Option.bind_eq_some_iff.mp h1 with ⟨dSrc, hd2, h2⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
      simp only [emitClean_cons, emitClean_nil]
      refine wp_argPair11_10 w s hd1 hd2 hd_h hs_h hs_sc fun rv11 rv10 hrv11 hrv10 => ?_
      have hfr2 : X64RegFrame s { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 rv10 }
          (rd :: x64Scratch) :=
        ((X64RegFrame.of_set64 s .r11 rv11 s.status).mono (by simp [x64Scratch])).set64
          (by simp [x64Scratch]) rv10 s.status
      exact tail_wp (restoreRcx := false) hrv11 hrv10 (by simp) (by simp) rfl rfl
        (fun p => shiftMask_imm_eq w cb p s) rfl hfr2 (fun h => by cases h)
  | gpr rc =>
    simp only [opFunnelIns, Option.bind_eq_bind] at hc
    rcases Option.bind_eq_some_iff.mp hc with ⟨dDst, hd1, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨dSrc, hd2, h2⟩
    have hc_reg := (GprHolds.bits_iff w _ _).1 hpc
    have hrc_mod' : ∀ (s0 : MachineData), s0.regs.get64 .rcx = s.regs.get64 rc →
        ∀ [Labels] (p : Std.Rco Int64), ShiftCountExpr.cl.interpMasked s0 p w = vc.toNat % w.bits := by
      intro s0 hget _ p; have hrcx0 : s0.regs.rcx.toBitVec = s.regs.get64 rc := hget
      have hvc := congrArg BitVec.toNat hc_reg; simp only [BitVec.toNat_setWidth] at hvc
      have h5 : (31 : Nat) = 2 ^ 5 - 1 := rfl; have h6 : (63 : Nat) = 2 ^ 6 - 1 := rfl
      rcases hw with rfl | rfl <;>
        simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, hrcx0, BitVec.take,
          BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Width.bits, h5, h6,
          Nat.and_two_pow_sub_one_eq_mod] at hvc ⊢
      · rw [Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 8),
          ← Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 32), hvc]
      · rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 8),
          ← Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 64), hvc]
    have hrc_sc := ne_of_not_mem_x64Scratch (hargs rc (by simp [PArg.gprs]))
    have hrd_sc := ne_of_not_mem_x64Scratch hrd
    by_cases hrcx : rd == .rcx
    · have hrd_c : rd = .rcx := (beq_reg64_iff rd .rcx).1 hrcx; subst hrd_c
      simp only [hrcx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      simp only [List.cons_append, emitClean_cons]
      refine wp_argPair11_10 w s hd1 hd2 hd_h hs_h hs_sc fun rv11 rv10 hrv11 hrv10 => ?_
      have hfr2 : X64RegFrame s { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 rv10 }
          (.rcx :: x64Scratch) :=
        ((X64RegFrame.of_set64 s .r11 rv11 s.status).mono (by simp [x64Scratch])).set64
          (by simp [x64Scratch]) rv10 s.status
      have hmv :
          _root_.Program.wp (emitClean (if rc == .rcx then [] else [movI .rcx rc])) (fun s3 =>
          s3.regs.get64 .r11 = rv11 ∧ s3.regs.get64 .r10 = rv10 ∧
          s3.regs.get64 .rcx = s.regs.get64 rc ∧
          X64RegFrame s s3 (.rcx :: x64Scratch) ∧ s3.dmem = s.dmem ∧ s3.zmms = s.zmms) E
          { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 rv10 } := by
        by_cases hrc : rc == .rcx
        · have heq := (beq_reg64_iff rc .rcx).1 hrc; subst heq
          simp only [hrc, ↓reduceIte, emitClean_nil]
          exact _root_.Program.wp_nil ⟨by simp, by simp, by simp, hfr2, rfl, rfl⟩
        · simp only [hrc, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movD _ .rcx rc)) ?_; rintro _ rfl
          exact ⟨by simp, by simp, by simp [hrc_sc.1.symm, hrc_sc.2.symm],
            hfr2.set64 List.mem_cons_self _ s.status, rfl, rfl⟩
      change _root_.Program.wp (emitClean ((if rc == .rcx then [] else [movI .rcx rc]) ++
        [x64InsI w (if isRight then .shrd (.reg (regW w .r11)) (regW w .r10) .cl
          else .shld (.reg (regW w .r11)) (regW w .r10) .cl),
         movWI w .rcx .r11])) _ E _
      rw [emitClean_append]
      refine Program.wp.append hmv ?_; rintro s3 ⟨h11_3, h10_3, hrcx3, hfr3, hm3, hz3⟩
      simp only [emitClean_cons, emitClean_nil]
      exact tail_wp (restoreRcx := false) hrv11 hrv10 h11_3 h10_3 hm3 hz3
        (fun p => hrc_mod' s3 hrcx3 p) rfl hfr3 (fun h => by cases h)
    · have hrd_ne_c : rd ≠ .rcx := fun h => hrcx ((beq_reg64_iff rd .rcx).2 h)
      by_cases hrcd : rc == rd
      · have hrc_eq : rc = rd := (beq_reg64_iff rc rd).1 hrcd; subst rc
        simp only [hrcx, Bool.false_eq_true, ↓reduceIte, hrcd, Option.some.injEq,
          Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine wp_argPair11_10 w s hd1 hd2 hd_h hs_h hs_sc fun rv11 rv10 hrv11 hrv10 => ?_
        have hfr2 : X64RegFrame s { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 rv10 }
            (.rcx :: rd :: x64Scratch) :=
          ((X64RegFrame.of_set64 s .r11 rv11 s.status).mono (by simp [x64Scratch])).set64
            (by simp [x64Scratch]) rv10 s.status
        refine wp_xorSwap64 _ .rcx rd hrd_ne_c.symm fun st3 => ?_
        exact tail_wp (restoreRcx := true) hrv11 hrv10
          (by simp [hrd_sc.2]) (by simp [hrd_sc.1]) rfl rfl
          (fun p => hrc_mod' _ (by simp [hrd_ne_c, hrd_sc.1.symm, hrd_sc.2.symm]) p) rfl
          ((hfr2.set64 List.mem_cons_self _ st3).set64 (by simp) _ st3)
          (fun _ => by simp [hrd_sc.1.symm, hrd_sc.2.symm])
      · simp only [hrcx, hrcd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        simp only [List.cons_append, emitClean_cons]
        have hrc_ne_rd : rc ≠ rd := fun h => hrcd ((beq_reg64_iff rc rd).2 h)
        refine wp_argPair11_10 w s hd1 hd2 hd_h hs_h hs_sc fun rv11 rv10 hrv11 hrv10 => ?_
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movD _ rd .rcx)) ?_; rintro s3 rfl
        have hfr2 : X64RegFrame s { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 rv10 }
            (.rcx :: rd :: x64Scratch) :=
          ((X64RegFrame.of_set64 s .r11 rv11 s.status).mono (by simp [x64Scratch])).set64
            (by simp [x64Scratch]) rv10 s.status
        have hfr3 := hfr2.set64 (w := rd) (by simp)
          (((s.regs.set64 .r11 rv11).set64 .r10 rv10).get64 .rcx) s.status
        have hmv :
            _root_.Program.wp (emitClean (if rc == .rcx then [] else [movI .rcx rc])) (fun s4 =>
            s4.regs.get64 .r11 = rv11 ∧ s4.regs.get64 .r10 = rv10 ∧
            s4.regs.get64 rd = s.regs.get64 .rcx ∧
            s4.regs.get64 .rcx = s.regs.get64 rc ∧ X64RegFrame s s4 (.rcx :: rd :: x64Scratch) ∧
            s4.dmem = s.dmem ∧ s4.zmms = s.zmms) E
            { s with regs :=
                ((s.regs.set64 .r11 rv11).set64 .r10 rv10).set64 rd (s.regs.get64 .rcx) } := by
          by_cases hrc : rc == .rcx
          · have heq := (beq_reg64_iff rc .rcx).1 hrc; subst heq
            simp only [hrc, ↓reduceIte, emitClean_nil]
            exact _root_.Program.wp_nil ⟨by simp [hrd_sc.2], by simp [hrd_sc.1], by simp,
              by simp [hrd_ne_c], hfr3, rfl, rfl⟩
          · simp only [hrc, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
            refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movD _ .rcx rc)) ?_; rintro _ rfl
            exact ⟨by simp [hrd_sc.2], by simp [hrd_sc.1], by simp [hrd_ne_c.symm],
              by simp [hrc_ne_rd.symm, hrc_sc.1.symm, hrc_sc.2.symm],
              hfr3.set64 List.mem_cons_self _ s.status, rfl, rfl⟩
        change _root_.Program.wp (emitClean ((if rc == .rcx then [] else [movI .rcx rc]) ++
          [x64InsI w (if isRight then .shrd (.reg (regW w .r11)) (regW w .r10) .cl
            else .shld (.reg (regW w .r11)) (regW w .r10) .cl),
           movI .rcx rd, movWI w rd .r11])) _ E _
        rw [emitClean_append]
        refine Program.wp.append hmv ?_; rintro s4 ⟨h11_4, h10_4, hrd4, hrcx4, hfr4, hm4, hz4⟩
        simp only [emitClean_cons, emitClean_nil]
        exact tail_wp (restoreRcx := true) hrv11 hrv10 h11_4 h10_4 hm4 hz4
          (fun p => hrc_mod' s4 hrcx4 p) rfl hfr4 (fun _ => hrd4)

theorem opFunnel_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (hw : w = .W32 ∨ w = .W64)
    (isRight : Bool) {pa pb pc : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb vc : BitVec w.bits} {s : MachineData}
    (hc : opFunnelIns w isRight pa pb pc rd = some (c, clob)) (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs ++ pc.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hpc : x64Mach.PArgHolds s (.bits w.bits) pc vc) :
    _root_.Program.wp (emitClean c) (OpPost1 (.bits w.bits) rd
      (if isRight then ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits
       else ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits) clob s) E s :=
  Program.wp.mono (opFunnel_z false w hw isRight (fun h => by cases h) hc hrd hargs hpa hpb hpc)
    fun _ h => h.1

theorem opFunnel_zero32_spec [Host] {E : Int64 → MachineData → Prop} (isRight : Bool)
    {pa pb pc : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb vc : BitVec 32} {s : MachineData}
    (hz : match pc with
      | .gpr _ => True
      | .imm cb => cb.toNat % 32 ≠ 0 ∨ (if isRight then pb else pa) ≠ .gpr rd
      | .vec _ => False)
    (hc : opFunnelIns .W32 isRight pa pb pc rd = some (c, clob)) (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs ++ pc.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits 32) pa va) (hpb : x64Mach.PArgHolds s (.bits 32) pb vb)
    (hpc : x64Mach.PArgHolds s (.bits 32) pc vc) :
    _root_.Program.wp (emitClean c) (OpPostZ true .W32 rd
      (if isRight then ((va ++ vb) >>> (vc.toNat % 32)).extractLsb' 0 32
       else ((va ++ vb) <<< (vc.toNat % 32)).extractLsb' 32 32) clob s) E s :=
  opFunnel_z true .W32 (.inl rfl) isRight (fun _ => ⟨rfl, by cases pc <;> exact hz⟩)
    hc hrd hargs hpa hpb hpc

/-! ## 5. `x64Gpr_op_noLab` -/

theorem x64Gpr_op_noLab {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    (h : x64Gpr.op code pas dsts vh = some (c, clob)) : ∀ l, Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab h

end LeanQbe.T.Amd64
