module

public import LeanQbe.T.Amd64.IselLemmas2
public import LeanQbe.T.Amd64.IselLemmasMask
import LeanQbe.T.Logic.MemLemmas

/-!
# x64 Scalar `GprTarget` Proofs — Part 3a (`opCmp`, `testOp`, `cmpMem`, `testMem`, `opSelect`)

Proves `opCmp_spec`, `testOp_spec`, `cmpMem_spec`, `testMem_spec`, and `opSelect_spec` /
`opSelect_zero32_spec` (`opShift`, `opFunnel`, and `x64Gpr_op_noLab` follow in `IselLemmas3`).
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
  delta cmpRegImmIns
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
  cases pa <;> cases pb <;> (delta cmpDirectIns at hc; dsimp only at hc) <;> try (cases hc; done)
  · rename_i rx ry; simp only [Option.some.injEq] at hc; subst hc
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s rx ry)) ?_
    rintro s' rfl; exact ⟨fun _ _ => rfl, rfl, rfl, fun _ => by rw [hpa.2, hpb.2]⟩
  · rename_i rx cy; rcases hpb with rfl; simp only [Option.some.injEq] at hc; subst hc
    exact wp_cmpRegImm w rx cy va s (hargs rx (List.mem_append_left _ List.mem_cons_self)) hpa.2
  · rename_i cx ry; rcases hpa with rfl; simp only [Option.some.injEq] at hc; subst hc
    simp only [emitClean_cons, emitClean_nil]
    have hry := (ne_of_not_mem_x64Scratch
      (hargs ry (List.mem_append_right [] List.mem_cons_self))).1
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
  | vec _ => delta opCmpIns at hc; dsimp only at hc; cases hc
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
      · delta Machine.PDstHolds; dsimp only; delta GprHolds; dsimp only
        rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hst1 cond, hcond]
      · cases hfl lf hlf; rw [← hxy.1, ← hxy.2]; exact x64FlagCmpOk_of_subFlags hwn hst1
    cases pa with
    | imm cx =>
      cases pb with
      | imm cy =>
        delta opCmpIns at hc; dsimp only at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; rcases hpa with rfl; rcases hpb with rfl
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) ?_
        rintro s' rfl
        exact ⟨opPostDst_gpr_bool
            (by cases co.evalBits cx cy <;> rfl) (updFlags_of_status_eq rfl _),
          fun _ hfl => by
            delta x64CmpFlagsOut at hfl; dsimp only at hfl; rw [hbw] at hfl; cases hfl⟩
      | gpr ry =>
        rcases hpa with rfl; delta opCmpIns at hc; dsimp only at hc
        split at hc
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          exact useSetcc _ vb cx (condOf co.swap) false ⟨rfl, rfl⟩
            (fun lf hlf => by
              delta x64CmpFlagsOut at hlf; dsimp only at hlf
              have hcond' : (!(w == .W64) || fitsImm32 (cx.setWidth 64)) = true := hcond
              rw [hbw, hw64, hcond'] at hlf; cases hlf; rfl)
            (by rw [cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
            (wp_cmpRegImm w ry cx vb s
              (hargs ry (List.mem_append_right [] List.mem_cons_self)) hpb.2)
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          exact useSetcc _ cx vb (condOf co) true ⟨rfl, rfl⟩
            (fun lf hlf => by
              delta x64CmpFlagsOut at hlf; dsimp only at hlf
              have hcond' : (!(w == .W64) || fitsImm32 (cx.setWidth 64)) = false :=
                Bool.eq_false_iff.mpr hcond
              rw [hbw, hw64, hcond'] at hlf; cases hlf; rfl)
            (cond_subFlags hwn _ _ _) rfl rfl
            (wp_cmpImmReg w false ry cx vb s
              (hargs ry (List.mem_append_right [] List.mem_cons_self)) hpb.2)
      | vec _ =>
        delta opCmpIns at hc; dsimp only at hc; delta cmpDirectIns at hc; dsimp only at hc
        cases hc
    | gpr rx =>
      have runDirect (hd : Option.bind (cmpDirectIns w (.gpr rx) pb)
          (fun seq => some (seq ++ setccOnlyIns rd (condOf co), maskAll)) = some (c, clob))
          (hfl0 : ∀ lf, x64CmpFlagsOut co w.bits (.gpr rx) pb (.gpr rd) = some lf → lf = true) :
          _root_.Program.wp (emitClean c)
            (fun s' => OpPostDst1 .bool (.gpr rd) (co.evalBits va vb) clob s s' ∧
              ∀ lf, x64CmpFlagsOut co w.bits (.gpr rx) pb (.gpr rd) = some lf →
                FlagCmpOk x64Mach x64Gpr s'
                  (if lf then va else vb) (if lf then vb else va) false) E s := by
        rcases Option.bind_eq_some_iff.mp hd with ⟨seq, hseq, hm⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        exact useSetcc _ va vb (condOf co) true ⟨rfl, rfl⟩ hfl0
          (cond_subFlags hwn _ _ _) rfl rfl (wp_cmpDirect w hseq hargs hpa hpb)
      cases pb with
      | vec _ =>
        delta opCmpIns at hc; dsimp only at hc; delta cmpDirectIns at hc; dsimp only at hc
        cases hc
      | gpr _ =>
        exact runDirect hc fun lf hlf => by
          delta x64CmpFlagsOut at hlf; dsimp only at hlf; rw [hbw] at hlf; cases hlf; rfl
      | imm _ =>
        exact runDirect hc fun lf hlf => by
          delta x64CmpFlagsOut at hlf; dsimp only at hlf; rw [hbw] at hlf; cases hlf; rfl
    | vec _ =>
      cases pb <;> (
        delta opCmpIns at hc; dsimp only at hc; delta cmpDirectIns at hc; dsimp only at hc
        cases hc)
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
      · delta Machine.PDstHolds; dsimp only; rw [hst1 cc, hcc]
      · cases hfl lf hlf; rw [← hxy.1, ← hxy.2]; exact x64FlagCmpOk_of_subFlags hwn hst1
    cases pa with
    | imm cx =>
      cases pb with
      | gpr ry =>
        rcases hpa with rfl; delta opCmpIns at hc; dsimp only at hc
        split at hc
        · rename_i hcond
          have hcc := (beq_cond_iff cc _).1 ((Bool.and_eq_true ..).mp hcond).1
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          exact finish _ vb cx false ⟨rfl, rfl⟩
            (fun lf hlf => by
              delta x64CmpFlagsOut at hlf; dsimp only at hlf
              have hcond' :
                  (cc == condOf co.swap && (!(w == .W64) || fitsImm32 (cx.setWidth 64))) = true :=
                hcond
              rw [hbw, hw64, hcond'] at hlf; cases hlf; rfl)
            (by rw [hcc, cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
            (wp_cmpRegImm w ry cx vb s
              (hargs ry (List.mem_append_right [] List.mem_cons_self)) hpb.2)
        · rename_i hnot
          have hnot' :
              (cc == condOf co.swap && (!(w == .W64) || fitsImm32 (cx.setWidth 64))) = false :=
            Bool.eq_false_iff.mpr hnot
          split at hc
          · rename_i hcc; have hcc' := (beq_cond_iff cc _).1 hcc
            simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
            exact finish _ cx vb true ⟨rfl, rfl⟩
              (fun lf hlf => by
                delta x64CmpFlagsOut at hlf; dsimp only at hlf
                rw [hbw, hw64, hnot', hcc] at hlf; cases hlf; rfl)
              (by rw [hcc', cond_subFlags hwn]) rfl rfl
              (wp_cmpImmReg w false ry cx vb s
                (hargs ry (List.mem_append_right [] List.mem_cons_self)) hpb.2)
          · rename_i hnot2
            split at hc <;> try contradiction
            rename_i hcc; have hcc' := (beq_cond_iff cc _).1 hcc
            simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
            have hnot2' : (cc == condOf co) = false := Bool.eq_false_iff.mpr hnot2
            have hcw_f : (!(w == .W64) || fitsImm32 (cx.setWidth 64)) = false := by
              simpa [hcc] using hnot'
            exact finish _ vb cx false ⟨rfl, rfl⟩
              (fun lf hlf => by
                delta x64CmpFlagsOut at hlf; dsimp only at hlf
                rw [hbw, hw64, hcc, Bool.true_and, hcw_f, hnot2'] at hlf; cases hlf; rfl)
              (by rw [hcc', cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
              (wp_cmpImmReg w true ry cx vb s
                (hargs ry (List.mem_append_right [] List.mem_cons_self)) hpb.2)
      | imm cy =>
        delta opCmpIns at hc; dsimp only at hc; simp only [Option.bind_eq_bind] at hc
        split at hc
        · rename_i hcc; have hcc' := (beq_cond_iff cc _).1 hcc
          rcases Option.bind_eq_some_iff.mp hc with ⟨seq, hseq, hm⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
          exact finish _ va vb true ⟨rfl, rfl⟩
            (fun lf hlf => by
              delta x64CmpFlagsOut at hlf; dsimp only at hlf; rw [hbw, hcc] at hlf; cases hlf; rfl)
            (by rw [hcc', cond_subFlags hwn]) rfl rfl (wp_cmpDirect w hseq hargs hpa hpb)
        · rename_i hnot
          split at hc <;> try contradiction
          rename_i hcc; have hcc' := (beq_cond_iff cc _).1 hcc
          rcases Option.bind_eq_some_iff.mp hc with ⟨seq, hseq, hm⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
          have hargs' : ∀ r ∈ (PArg.imm cy : PArg Reg64 RegMm CondCode (.bits w.bits)).gprs ++
              (PArg.imm cx : PArg Reg64 RegMm CondCode (.bits w.bits)).gprs, r ∉ x64Scratch :=
            fun _ hr => nomatch hr
          exact finish _ vb va false ⟨rfl, rfl⟩
            (fun lf hlf => by
              have hnotF : (cc == condOf co) = false := Bool.eq_false_iff.mpr fun h => hnot h
              delta x64CmpFlagsOut at hlf; dsimp only at hlf
              rw [hbw, hnotF, hcc] at hlf; cases hlf; rfl)
            (by rw [hcc', cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
            (wp_cmpDirect w hseq hargs' hpb hpa)
      | vec _ =>
        delta opCmpIns at hc; dsimp only at hc; delta cmpDirectIns at hc; dsimp only at hc
        by_cases h1 : cc == condOf co
        · rw [h1] at hc; cases hc
        · rw [Bool.eq_false_iff.mpr h1] at hc
          by_cases h2 : cc == condOf co.swap
          · rw [h2] at hc; cases hc
          · rw [Bool.eq_false_iff.mpr h2] at hc; cases hc
    | gpr rx =>
      have runDirectFlag
          (hd : (if cc == condOf co then
              Option.bind (cmpDirectIns w (.gpr rx) pb) fun seq => some (seq, maskAll)
            else if cc == condOf co.swap then
              Option.bind (cmpDirectIns w pb (.gpr rx)) fun seq => some (seq, maskAll)
            else none) = some (c, clob))
          (hflT : (cc == condOf co) = true →
            ∀ lf, x64CmpFlagsOut co w.bits (.gpr rx) pb (.flag cc) = some lf → lf = true)
          (hflF : (cc == condOf co) = false → (cc == condOf co.swap) = true →
            ∀ lf, x64CmpFlagsOut co w.bits (.gpr rx) pb (.flag cc) = some lf → lf = false) :
          _root_.Program.wp (emitClean c)
            (fun s' => OpPostDst1 .bool (.flag cc) (co.evalBits va vb) clob s s' ∧
              ∀ lf, x64CmpFlagsOut co w.bits (.gpr rx) pb (.flag cc) = some lf →
                FlagCmpOk x64Mach x64Gpr s'
                  (if lf then va else vb) (if lf then vb else va) false) E s := by
        by_cases hcc : (cc == condOf co) = true
        · rw [ite_eq_left hcc] at hd
          have hcc' := (beq_cond_iff cc _).1 hcc
          rcases Option.bind_eq_some_iff.mp hd with ⟨seq, hseq, hm⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
          exact finish _ va vb true ⟨rfl, rfl⟩ (hflT hcc)
            (by rw [hcc', cond_subFlags hwn]) rfl rfl (wp_cmpDirect w hseq hargs hpa hpb)
        · rw [ite_eq_right hcc] at hd
          by_cases hccs : (cc == condOf co.swap) = true
          · rw [ite_eq_left hccs] at hd
            have hcc' := (beq_cond_iff cc _).1 hccs
            rcases Option.bind_eq_some_iff.mp hd with ⟨seq, hseq, hm⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
            have hargs' : ∀ r ∈ pb.gprs ++ [rx], r ∉ x64Scratch :=
              fun r hr => hargs r (by simp only [List.mem_append] at hr ⊢; exact hr.symm)
            exact finish _ vb va false ⟨rfl, rfl⟩ (hflF (Bool.eq_false_iff.mpr hcc) hccs)
              (by rw [hcc', cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
              (wp_cmpDirect w hseq hargs' hpb hpa)
          · rw [ite_eq_right hccs] at hd; cases hd
      cases pb with
      | vec _ =>
        delta opCmpIns at hc; dsimp only at hc; delta cmpDirectIns at hc; dsimp only at hc
        by_cases h1 : cc == condOf co
        · rw [h1] at hc; cases hc
        · rw [Bool.eq_false_iff.mpr h1] at hc
          by_cases h2 : cc == condOf co.swap
          · rw [h2] at hc; cases hc
          · rw [Bool.eq_false_iff.mpr h2] at hc; cases hc
      | gpr _ =>
        exact runDirectFlag hc
          (fun hcc _ hlf => by
            delta x64CmpFlagsOut at hlf; dsimp only at hlf; rw [hbw, hcc] at hlf; cases hlf; rfl)
          (fun hnotF hccs _ hlf => by
            delta x64CmpFlagsOut at hlf; dsimp only at hlf
            rw [hbw, hnotF, hccs] at hlf; cases hlf; rfl)
      | imm _ =>
        exact runDirectFlag hc
          (fun hcc _ hlf => by
            delta x64CmpFlagsOut at hlf; dsimp only at hlf; rw [hbw, hcc] at hlf; cases hlf; rfl)
          (fun hnotF hccs _ hlf => by
            delta x64CmpFlagsOut at hlf; dsimp only at hlf
            rw [hbw, hnotF, hccs] at hlf; cases hlf; rfl)
    | vec _ =>
      cases pb <;> (
        delta opCmpIns at hc; dsimp only at hc; delta cmpDirectIns at hc; dsimp only at hc
        by_cases h1 : cc == condOf co
        · rw [h1] at hc; cases hc
        · rw [Bool.eq_false_iff.mpr h1] at hc
          by_cases h2 : cc == condOf co.swap
          · rw [h2] at hc; cases hc
          · rw [Bool.eq_false_iff.mpr h2] at hc; cases hc)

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
  cases pa <;> cases pb <;> (delta testDirectIns at hc; dsimp only at hc) <;> try (cases hc; done)
  · rename_i rx ry; simp only [Option.some.injEq] at hc; subst hc
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w s rx ry)) ?_
    rintro s' ⟨af, rfl⟩
    exact ⟨fun _ _ => rfl, rfl, rfl, fun neg => by
      rw [hpa.2, hpb.2]; exact cond_testFlags_z va vb af neg⟩
  · rename_i rx cy; rcases hpb with rfl; simp only [Option.some.injEq] at hc; subst hc
    exact wp_testRegImm w rx cy va s (hargs rx (List.mem_append_left _ List.mem_cons_self)) hpa.2
  · rename_i cx ry; rcases hpa with rfl; simp only [Option.some.injEq] at hc; subst hc
    refine Program.wp.mono (wp_testRegImm w ry cx vb s
      (hargs ry (List.mem_append_right [] List.mem_cons_self)) hpb.2) ?_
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
    · delta Machine.PDstHolds; dsimp only; delta GprHolds; dsimp only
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
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  refine withWidth_elim hc fun w hn hw => ?_
  subst hn
  let want := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w.bits
  let wantCc : CondCode := if neg then .nz else .z
  cases pd with
  | vec _ => simp at hw
  | gpr rd =>
    have stepDir (hmap :
        (testDirectIns w pa pb).bind (fun t => some (t ++ setccOnlyIns rd wantCc, maskAll)) =
          some (ci, clob)) :
        x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci)
          ((PDst.gpr rd : PDst Reg64 RegMm CondCode .bool).gprs ++ x64Scratch) [] clob s
          (fun s' =>
            let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w.bits
            x64Mach.PDstHolds s' .bool (.gpr rd) res ∧
            (clob ≠ FlagMask.none →
              (if neg then CondCode.nz else CondCode.z).interp s'.status = res) ∧
            x64Mach.mem s' = x64Mach.mem s) post := by
      rcases Option.bind_eq_some_iff.mp hmap with ⟨t, ht, hm⟩
      rcases Prod.mk.inj (Option.some.inj hm) with ⟨rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (finish_boolDst_wp (pd := .gpr rd) (cc := wantCc) (want := want)
          (Program.wp.mono (wp_testDirect w ht hargs hpa hpb) fun s1 ⟨hr, hm, hz, hst⟩ =>
            ⟨hr, hm, hz, hst neg⟩))
          fun s' ⟨⟨h1, h2, h3⟩, hfr⟩ => ⟨⟨h1, (fun _ => h2), h3⟩, hfr⟩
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
        · delta Machine.PDstHolds; dsimp only; delta GprHolds; dsimp only
          rw [Reg64s.get64_set64_same]
          cases (if neg then CmpOp.ne else CmpOp.eq).evalBits (cx &&& cy) 0#w.bits <;> rfl
        · intro r hr
          exact Reg64s.get64_set64_of_ne _ rd r _ (fun e => hr (e ▸ List.mem_cons_self))
      | gpr _ | vec _ => dsimp only at hw; exact stepDir hw
    | gpr _ | vec _ => dsimp only at hw; exact stepDir hw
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
    cases neg <;> cases hcc <;> rfl
  subst hcc_eq
  exact fun hinf kont =>
    x64Gpr_testOp_core hc0 hargs hdst hpa hpb hinf fun s' ⟨h1, h2, h3⟩ hfr =>
      kont s' ⟨h1, h2 hcl, h3⟩ hfr

private theorem wp_cmp_mem_reg [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va : BitVec w.bits) (ry : Reg64)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.cmp (.mem addr) (.reg (regW w ry)))]
      (· = { s with status := subFlags va ((s.regs.get64 ry).setWidth w.bits) }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, regW, t_step_simp, MachineData.load,
    Kraken.Effects.All_require_read_access,
    haddr, hi] <;> exact Or.inl ⟨trivial, rfl⟩

private theorem wp_cmp_reg_mem [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va : BitVec w.bits) (ry : Reg64)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.cmp (.reg (regW w ry)) (.regOrMem (.mem addr)))]
      (· = { s with status := subFlags ((s.regs.get64 ry).setWidth w.bits) va }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, regW, t_step_simp, MachineData.load,
    Kraken.Effects.All_require_read_access,
    haddr, hi] <;> exact Or.inl ⟨trivial, rfl⟩

theorem wp_cmp_mem_imm [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va cy : BitVec w.bits)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.cmp (.mem addr) (immBitsOp w cy))]
      (· = { s with status := subFlags va cy }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  have htr : (cy.signExtend 64).truncate w.bits = cy :=
    truncate_signExtend_64 (width_bits_le_64 w) cy
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, immBitsOp, t_step_simp, Int64.toBitVec_ofBitVec, htr,
    MachineData.load, Kraken.Effects.All_require_read_access, haddr, hi] <;> exact Or.inl ⟨trivial,
      rfl⟩

theorem wp_test_mem_reg [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va : BitVec w.bits) (ry : Reg64)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.test (.mem addr) (.reg (regW w ry)))]
      (fun s' => ∃ af,
        s' = { s with status := testFlags va ((s.regs.get64 ry).setWidth w.bits) af })
      E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, regW, t_step_simp, MachineData.load,
    Kraken.Effects.All_require_read_access,
    haddr, hi, Kraken.Effects.All] <;> intro af <;> exact Or.inl ⟨trivial, af, rfl⟩

theorem wp_test_mem_imm [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va cy : BitVec w.bits)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.test (.mem addr) (immBitsOp w cy))]
      (fun s' => ∃ af, s' = { s with status := testFlags va cy af }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  have htr : (cy.signExtend 64).truncate w.bits = cy :=
    truncate_signExtend_64 (width_bits_le_64 w) cy
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, immBitsOp, t_step_simp, Int64.toBitVec_ofBitVec, htr,
    MachineData.load, Kraken.Effects.All_require_read_access, haddr, hi, Kraken.Effects.All] <;>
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
  | vec _ => delta cmpMemCoreIns at hcore; dsimp only at hcore; cases hcore
  | gpr ry =>
    have hry10 := (ne_of_not_mem_x64Scratch
      (hregs ry (List.mem_append_right _ List.mem_cons_self))).1
    have hry : (s1.regs.get64 ry).setWidth w.bits = vb := by rw [hr1 ry hry10, hpb.2]
    cases swapped
    · delta cmpMemCoreIns at hcore; dsimp only at hcore
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcore
      subst hcore; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (wp_cmp_mem_reg w s1 _ (a.eval s.regs.get64) va ry
        (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
      rintro s2 rfl
      exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, by simp [hry]⟩
    · delta cmpMemCoreIns at hcore; dsimp only at hcore
      simp only [↓reduceIte, Option.some.injEq] at hcore
      subst hcore; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (wp_cmp_reg_mem w s1 _ (a.eval s.regs.get64) va ry
        (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
      rintro s2 rfl
      exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, by simp [hry]⟩
  | imm cy =>
    rcases hpb with rfl; cases swapped
    · delta cmpMemCoreIns at hcore; dsimp only at hcore
      simp only [Bool.false_eq_true, ↓reduceIte] at hcore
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
    · delta cmpMemCoreIns at hcore; dsimp only at hcore
      simp only [↓reduceIte, Option.some.injEq] at hcore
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
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc0
  delta x64CmpMemIns at hc; dsimp only at hc
  have hva : x64AddrValid a = true := by
    cases hv : x64AddrValid a
    · rw [hv] at hc; cases hc
    · rfl
  simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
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
    · delta Machine.PDstHolds; dsimp only; delta GprHolds; dsimp only
      rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hst1,
        ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true), cond_subFlags hwn co va vb]
    · cases hlf
      exact x64FlagCmpOk_of_subFlags hwn fun _ => by simp [hst1]
    · intro r hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (fun e => hr (e ▸ List.mem_cons_self)),
        hr1 r (fun hm => hr (List.mem_cons_of_mem _ hm))]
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
      · delta Machine.PDstHolds; dsimp only; simp only [hst1, hcc', Bool.false_eq_true, ↓reduceIte]
        rw [cond_subFlags hwn co va vb]
      · dsimp only [x64CmpMemFlagsOut] at hlf; rw [hcc] at hlf; cases hlf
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
      · delta Machine.PDstHolds; dsimp only; simp only [hst1, hcc', ↓reduceIte]
        rw [cond_subFlags hwn, CmpOp.swap_evalBits]
      · dsimp only [x64CmpMemFlagsOut] at hlf
        rw [Bool.eq_false_iff.mpr hnot, hcc] at hlf; cases hlf
        exact x64FlagCmpOk_of_subFlags hwn fun _ => by
          simp only [hst1, ↓reduceIte, Bool.false_eq_true]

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
        · delta addAddrByteOff? at ha'; dsimp only at ha'; split at ha' <;> try contradiction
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
      have hry10 := (ne_of_not_mem_x64Scratch (hpb_ns ry List.mem_cons_self)).1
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
  delta x64TestMemIns at hc; dsimp only at hc
  have hva : x64AddrValid a = true := by
    cases hv : x64AddrValid a
    · rw [hv] at hc; cases hc
    · rfl
  simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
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
    cases neg <;> cases hcc <;> rfl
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
  | vec _ => cases pb <;> (delta selectFlagSeqIns at hc; dsimp only at hc; cases hc)
  | gpr ra =>
    have hra : (s.regs.get64 ra).setWidth w.bits = va := hpa.2
    cases pb with
    | vec _ => delta selectFlagSeqIns at hc; dsimp only at hc; cases hc
    | gpr rb =>
      delta selectFlagSeqIns at hc; dsimp only at hc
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
            fun _ hw => by
              subst hw; rw [show cw = .W32 from rfl]; delta movWVal; dsimp only
              simp [hwant_eq, hra],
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
      rcases hpb with rfl; delta selectFlagSeqIns at hc; dsimp only at hc
      have ha10 := (ne_of_not_mem_x64Scratch
        (hargs ra (List.mem_append_left _ List.mem_cons_self))).1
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
    | vec _ => delta selectFlagSeqIns at hc; dsimp only at hc; cases hc
    | gpr rb =>
      delta selectFlagSeqIns at hc; dsimp only at hc
      have hb10 := (ne_of_not_mem_x64Scratch
        (hargs rb (List.mem_append_right [] List.mem_cons_self))).1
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
      rcases hpb with rfl; delta selectFlagSeqIns at hc; dsimp only at hc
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
  | vec _ => delta opSelectIns at hc; dsimp only at hc; cases hc
  | imm b0 =>
    rcases hpc with rfl; delta opSelectIns at hc; dsimp only at hc
    cases z32
    · cases b0 <;> exact Program.wp.mono (opCopyBits_spec w hc (by assumption))
        fun _ h => ⟨h, fun h0 => by cases h0⟩
    · obtain ⟨rfl, hne⟩ := hz rfl
      cases b0 <;> exact opCopyBits_zero32_spec hne hc (by assumption)
  | flag cc =>
    delta opSelectIns at hc; dsimp only at hc
    have hcc : cc.interp s.status = b := hpc
    refine Program.wp.mono (wp_selectFlagSeq_z z32 w cc hz hc hrd hab hpa hpb) ?_
    rintro s' ⟨hrd', hzr, hfr, hm', hz', huf'⟩
    exact OpPostZ.of_regFrame (by rw [hrd', hcc]) (fun hz1 hw => by rw [hzr hz1 hw, hcc])
      hm' hfr hz' huf'
  | gpr rc =>
    have fallback (hmap :
        (selectFlagSeqIns w .nz pa pb rd).map
          (fun (seq, _) => (x64InsI .W8 (.test (.reg (b8 rc)) (.reg (b8 rc))) :: seq, maskAll)) =
          some (c, clob)) :
        _root_.Program.wp (emitClean c)
          (OpPostZ z32 w rd (if b then va else vb) clob s) E s := by
      rcases Option.map_eq_some_iff.mp hmap with ⟨⟨seq, cl0⟩, hseq, hm⟩
      rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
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
    cases pa with
    | imm ca =>
      cases pb with
      | imm cb =>
        delta opSelectIns at hc; dsimp only at hc
        cases hfast : selectGprMaskIns w rc ca cb rd with
        | some res =>
          rw [hfast] at hc; cases hc
          rcases hpa with rfl; rcases hpb with rfl
          refine Program.wp.mono (wp_selectGprMask_z z32 w rc hfast hpc) ?_
          rintro s' ⟨hrd', hzr, hfr, hm', hz', huf'⟩
          exact OpPostZ.of_regFrame hrd' hzr hm' (hfr.mono (by simp)) hz' huf'
        | none =>
          rw [hfast] at hc; exact fallback hc
      | gpr _ | vec _ =>
        delta opSelectIns at hc; dsimp only at hc; exact fallback hc
    | gpr _ | vec _ =>
      cases pb <;> (delta opSelectIns at hc; dsimp only at hc; exact fallback hc)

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

end LeanQbe.T.Amd64
