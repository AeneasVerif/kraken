module

public import LeanQbe.T.Amd64.IselLemmas6
import LeanQbe.T.Logic.MemLemmas

/-!
# x64 Scratch-Preserving `testOpScr?` & `testMemScr?` Proofs (`IselLemmasTestScr`)

Soundness of `x64TestOpScr` and `x64TestMemScr`, preserving `scrConsts` across `test`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T

/-! ## `x64TestOpScr` & `x64TestMemScr` Soundness (`testOpScr?` / `testMemScr?`) -/

private theorem wp_testDirectScr [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (scr : List (Reg64 × BitVec 64))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {c : List Instr}
    {scrOut : List (Reg64 × BitVec 64)} {va vb : BitVec w.bits} {s : MachineData}
    (hc : testDirectScrIns scr w pa pb = some (c, scrOut))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      ∀ neg : Bool, (if neg then CondCode.nz else CondCode.z).interp s'.status =
        (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w.bits) E s := by
  have regImm_wp (rx : Reg64) (cy : BitVec w.bits) (vx : BitVec w.bits)
      (hrx_sc : rx ∉ x64Scratch) (hrx : (s.regs.get64 rx).setWidth w.bits = vx)
      (hri : (if (w == .W32 || w == .W64) && fitsUImm8 (cy.setWidth 64) then
          ([x64InsI .W8 (.test (.reg (b8 rx)) (immBitsOp .W8 (cy.setWidth 8)))], scr)
        else if w != .W64 || fitsImm32 (cy.setWidth 64) then
          ([x64InsI w (.test (.reg (regW w rx)) (immBitsOp w cy))], scr)
        else if fitsUImm32 (cy.setWidth 64) then
          ([x64InsI .W32 (.test (.reg (d rx)) (immBitsOp .W32 (cy.setWidth 32)))], scr)
        else
          let (mv, r1, scr1) := x64MovImmScr scr (cy.setWidth 64)
          (mv ++ [x64InsI w (.test (.reg (regW w rx)) (.reg (regW w r1)))], scr1)) = (c, scrOut)) :
      _root_.Program.wp (emitClean c) (fun s' =>
        (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
        s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        ScrOk x64Mach x64Scratch scrOut s' ∧
        ∀ neg : Bool, (if neg then CondCode.nz else CondCode.z).interp s'.status =
          (if neg then CmpOp.ne else CmpOp.eq).evalBits (vx &&& cy) 0#w.bits) E s := by
    split at hri
    · rename_i h8
      simp only [Prod.mk.injEq] at hri; rcases hri with ⟨rfl, rfl⟩
      rcases Bool.and_eq_true_iff.mp h8 with ⟨hw3264', hfit8⟩
      have hw3264 : w = .W32 ∨ w = .W64 := by cases w <;> simp at hw3264' ⊢
      have h8le : 8 ≤ w.bits := by rcases hw3264 with rfl | rfl <;> decide
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_imm .W8 s rx (cy.setWidth 8))) ?_
      rintro s' ⟨af, rfl⟩
      refine ⟨fun _ _ => rfl, rfl, rfl, hscr, fun neg => ?_⟩
      have hva8 : (s.regs.get64 rx).setWidth 8 = vx.setWidth 8 := by
        rw [← hrx, BitVec.setWidth_setWidth_of_le _ h8le]
      rw [hva8]; exact cond_test_uimm8_z hw3264 vx cy af neg hfit8
    · split at hri
      · simp only [Prod.mk.injEq] at hri; rcases hri with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_imm w s rx cy)) ?_
        rintro s' ⟨af, rfl⟩
        exact ⟨fun _ _ => rfl, rfl, rfl, hscr,
          fun neg => by rw [hrx]; exact cond_testFlags_z vx cy af neg⟩
      · rename_i hnw
        have hw64 : w = .W64 := by cases w <;> first | rfl | exact absurd rfl hnw
        subst hw64
        split at hri
        · rename_i hu
          simp only [Prod.mk.injEq] at hri; rcases hri with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.mono
            (Directive.FallsTo.wp (fallsTo_test_imm .W32 s rx (cy.setWidth 32))) ?_
          rintro s' ⟨af, rfl⟩
          refine ⟨fun _ _ => rfl, rfl, rfl, hscr, fun neg => ?_⟩
          have hva32 : (s.regs.get64 rx).setWidth 32 = vx.setWidth 32 := by
            rw [← hrx, BitVec.setWidth_setWidth_of_le _ (by decide)]
          rw [hva32]; simpa using cond_test_uimm32_z vx cy af neg (by simpa using hu)
        · cases hmv : x64MovImmScr scr (cy.setWidth 64) with | mk mv pair => cases pair with
            | mk r1 scr1 =>
          rw [hmv] at hri; simp only [Prod.mk.injEq] at hri; rcases hri with ⟨rfl, rfl⟩
          obtain ⟨hr1_sc, hmv_wp⟩ := wp_x64MovImmScr (E := E) hmv hscr
          rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
          rintro s1 ⟨hr1_c, hscr1, hfr1, hm1, hz1, _⟩
          simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg .W64 s1 rx r1)) ?_
          rintro s2 ⟨af, rfl⟩
          refine ⟨fun r hr => hfr1 r (fun hm =>
              hr (by simp only [List.mem_singleton] at hm; exact hm ▸ hr1_sc)),
            hm1, hz1, hscr1, fun neg => ?_⟩
          have hrx1 : (s1.regs.get64 rx).setWidth 64 = vx := by
            rw [hfr1 rx (fun hm =>
              hrx_sc (by simp only [List.mem_singleton] at hm; exact hm ▸ hr1_sc)), hrx]
          rw [hrx1, hr1_c, setWidth_64_setWidth]
          exact cond_testFlags_z vx cy af neg
  cases pa <;> cases pb <;> simp only [testDirectScrIns] at hc <;> try contradiction
  · rename_i rx ry; simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w s rx ry)) ?_
    rintro s' ⟨af, rfl⟩
    exact ⟨fun _ _ => rfl, rfl, rfl, hscr,
      fun neg => by rw [hpa.2, hpb.2]; exact cond_testFlags_z va vb af neg⟩
  · rename_i rx cy; rcases hpb with rfl; simp only [Option.some.injEq] at hc
    exact regImm_wp rx cy va (hargs rx (by simp [PArg.gprs])) hpa.2 hc
  · rename_i cx ry; rcases hpa with rfl; simp only [Option.some.injEq] at hc
    refine Program.wp.mono (regImm_wp ry cx vb (hargs ry (by simp [PArg.gprs])) hpb.2 hc) ?_
    rintro s' ⟨hr, hm, hz, hsc, hst⟩
    exact ⟨hr, hm, hz, hsc, fun neg => by rw [hst neg, BitVec.and_comm]⟩
  · rename_i cx cy; rcases hpa with rfl; rcases hpb with rfl
    cases hmv1 : x64MovImmScr scr (cx.setWidth 64) with | mk mv1 p1 => cases p1 with
      | mk r1 scr1 =>
    cases hmv2 : x64MovImmScr scr1 (cy.setWidth 64) with | mk mv2 p2 => cases p2 with
      | mk r2 scr2 =>
    rw [hmv1, hmv2] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hr1_sc, hmv1_wp⟩ := wp_x64MovImmScr (E := E) hmv1 hscr
    rw [List.append_assoc, emitClean_append, emitClean_append]
    refine Program.wp.append hmv1_wp ?_
    rintro s1 ⟨hr1_c, hscr1, hfr1, hm1, hz1, _⟩
    obtain ⟨hr2_sc, hmv2_wp⟩ := wp_x64MovImmScr (E := E) hmv2 hscr1
    refine Program.wp.append hmv2_wp ?_
    rintro s2 ⟨hr2_c, hscr2, hfr2, hm2, hz2, _⟩
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w s2 r1 r2)) ?_
    rintro s3 ⟨af, rfl⟩
    have hr1_s2 : s2.regs.get64 r1 = cx.setWidth 64 := by
      by_cases h12 : r1 = r2
      · subst h12
        have hmem : (r1, cx.setWidth 64) ∈ scr1 := by
          unfold x64MovImmScr at hmv1
          split at hmv1 <;> simp only [Prod.mk.injEq] at hmv1 <;> rcases hmv1 with ⟨_, rfl, rfl⟩ <;>
            simp [x64ScrPut]
        have heqc : cx.setWidth 64 = cy.setWidth 64 := by
          unfold x64MovImmScr at hmv2
          cases hf : x64ScrFind? (cy.setWidth 64) scr1 with
          | some rf =>
            rw [hf] at hmv2; simp only [Prod.mk.injEq] at hmv2
            rcases hmv2 with ⟨_, hr1eq, _⟩; subst hr1eq
            unfold x64ScrFind? at hf
            rcases Option.map_eq_some_iff.mp hf with ⟨⟨rk, vk⟩, hfind, hreq⟩
            have hmem2 := List.mem_of_find?_eq_some hfind
            have hveq : vk = cy.setWidth 64 := beq_iff_eq.mp (by simpa using List.find?_some hfind)
            dsimp only at hreq; subst hreq hveq
            have he1 := (hscr1 _ hmem).2
            have he2 := (hscr1 _ hmem2).2
            exact he1.symm.trans he2
          | none =>
            rw [hf] at hmv2; simp only [Prod.mk.injEq] at hmv2
            rcases hmv2 with ⟨_, hr1eq, _⟩
            unfold x64MovImmScr at hmv1
            split at hmv1 <;> simp only [Prod.mk.injEq] at hmv1 <;>
              rcases hmv1 with ⟨_, h1', hscr1'⟩ <;> subst hscr1' <;>
              (rw [h1'] at hr1eq; simp only [x64ScrPut, x64ScrPick] at hr1eq;
                cases r1 <;> simp at hr1eq)
        rw [hr2_c, heqc]
      · rw [hfr2 r1 (by simp [h12]), hr1_c]
    refine ⟨fun r hr => by
        rw [hfr2 r (fun hm => hr (by simp only [List.mem_singleton] at hm; exact hm ▸ hr2_sc)),
          hfr1 r (fun hm => hr (by simp only [List.mem_singleton] at hm; exact hm ▸ hr1_sc))],
      hm2.trans hm1, hz2.trans hz1, hscr2, fun neg => ?_⟩
    rw [hr1_s2, hr2_c, setWidth_64_setWidth, setWidth_64_setWidth]
    exact cond_testFlags_z cx cy af neg

theorem x64Gpr_testOpScr_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {n : Nat} {neg : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64TestOpScr scr n neg pa pb pd = some (c, clob, scrOut))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits n) pa va) (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n
        x64Mach.PDstHolds s' .bool pd res ∧
        (x64Gpr.hasTestFlags = true → clob ≠ FlagMask.none →
          ∀ cc, x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc →
            x64Mach.evalCond s' cc = res) ∧
        (x64Gpr.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (x64Mach.getGpr s' rd) .bool res) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s') post := by
  unfold x64TestOpScr at hc0
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl', s''⟩, hw, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  unfold x64TestOpScrIns at hw
  refine withWidth_elim hw fun w hn hw' => ?_; subst hn
  let wantCc : CondCode := if neg then .nz else .z
  have hccEq : ∀ cc, x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc → cc = wantCc := by
    intro cc hcc
    cases neg <;> simp only [x64Gpr, Function.comp_apply, Option.some.injEq] at hcc <;>
      exact hcc.symm
  have finishGpr (rd : Reg64) (t : List Instr) (scr1 : List (Reg64 × BitVec 64))
      (hrd : rd ∉ x64Scratch)
      (ht : testDirectScrIns scr w pa pb = some (t, scr1))
      (heq : ci = t ++ setccOnlyIns rd wantCc) (hcl : cl' = maskAll) (hs : s'' = scr1) :
      x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci)
        ((PDst.gpr (VReg := RegMm) (Cond := CondCode) (t := .bool) rd).gprs ++ x64Scratch) [] cl' s
        (fun s' =>
          let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w.bits
          x64Mach.PDstHolds s' .bool (.gpr rd) res ∧
          (x64Gpr.hasTestFlags = true → cl' ≠ FlagMask.none →
            ∀ cc, x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc →
              x64Mach.evalCond s' cc = res) ∧
          (x64Gpr.zeroExtBoolCmp = true → ∀ rd',
            (PDst.gpr (VReg := RegMm) (Cond := CondCode) (t := .bool) rd) = .gpr rd' →
            AbiGprHolds (x64Mach.getGpr s' rd') .bool res) ∧
          x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch s'' s') post := by
    subst heq hcl hs
    refine x64_fallsTo_of_wp fun {_} _ => ?_
    rw [emitClean_append]
    refine Program.wp.append (wp_testDirectScr w scr ht hargs hscr hpa hpb) ?_
    rintro s1 ⟨hr1, hm1, hz1, hscr1, hst1⟩
    refine Program.wp.mono (wp_setccOnly s1 rd wantCc) ?_
    rintro s2 rfl
    refine ⟨⟨?_, (fun _ _ cc hcc => by rw [hccEq cc hcc]; exact hst1 neg),
      (fun hz => by cases hz), hm1, ?_⟩, x64_frame_of_eq ?_ hz1 (updFlags_maskAll _ _)⟩
    · dsimp only [Machine.PDstHolds, GprHolds]
      rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hst1 neg]
    · refine scrOk_mono hscr1 fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h =>
        hrd (h ▸ hr)
    · intro r hr
      simp only [PDst.gprs, List.cons_append, List.nil_append, List.mem_cons, not_or] at hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
        hr1 r (by
          simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false]
          exact fun h => h.elim hr.2.1 hr.2.2.1)]
  cases pd with
  | vec _ => simp at hw'
  | gpr rd =>
    have hrd : rd ∉ x64Scratch := hdst rd (by simp [PDst.gprs])
    cases pa with
    | imm cx =>
      cases pb with
      | imm cy =>
        rcases hpa with rfl; rcases hpb with rfl
        simp only [Option.some.injEq, Prod.mk.injEq] at hw'; rcases hw' with ⟨rfl, rfl, rfl⟩
        refine x64_fallsTo_of_wp fun {_} _ => ?_
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) ?_
        rintro s' rfl
        refine ⟨⟨?_, (fun _ hcl => absurd rfl hcl), (fun hz => by cases hz), rfl, ?_⟩,
          x64_frame_of_eq ?_ rfl (updFlags_of_status_eq rfl _)⟩
        · dsimp only [Machine.PDstHolds, GprHolds]
          rw [Reg64s.get64_set64_same]
          cases (if neg then CmpOp.ne else CmpOp.eq).evalBits (cx &&& cy) 0#w.bits <;> rfl
        · refine scrOk_mono hscr fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h =>
            hrd (h ▸ hr)
        · intro r hr
          simp only [PDst.gprs, List.cons_append, List.nil_append, List.mem_cons, not_or] at hr
          exact Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1)
      | gpr _ | vec _ =>
        simp only [Option.bind_eq_bind] at hw'
        rcases Option.bind_eq_some_iff.mp hw' with ⟨⟨t, scr1⟩, ht, hm⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
        exact finishGpr rd t scr1 hrd ht rfl rfl rfl
    | gpr _ | vec _ =>
      simp only [Option.bind_eq_bind] at hw'
      rcases Option.bind_eq_some_iff.mp hw' with ⟨⟨t, scr1⟩, ht, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      exact finishGpr rd t scr1 hrd ht rfl rfl rfl
  | flag cc =>
    simp only [Option.bind_eq_bind] at hw'
    by_cases hcc : (cc == wantCc) = true
    · simp only [wantCc] at hcc; simp only [hcc, ↓reduceIte] at hw'
      have hcc' : cc = wantCc := (beq_cond_iff cc wantCc).1 hcc
      rcases Option.bind_eq_some_iff.mp hw' with ⟨⟨t, scr1⟩, ht, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (wp_testDirectScr w scr ht hargs hscr hpa hpb)
          fun s1 ⟨hr1, hm1, hz1, hscr1, hst1⟩ =>
          ⟨⟨by dsimp only [Machine.PDstHolds]; rw [hcc']; exact hst1 neg,
            (fun _ _ cc' hcc'' => by rw [hccEq cc' hcc'']; exact hst1 neg),
            (fun hz => by cases hz), hm1, hscr1⟩,
           x64_frame_of_eq hr1 hz1 (updFlags_maskAll _ _)⟩
    · simp only [wantCc] at hcc; simp [hcc] at hw'

private theorem wp_testMemCoreScr [Host] {E : Int64 → MachineData → Prop} (w : Width) (neg : Bool)
    (scr : List (Reg64 × BitVec 64)) (a : AddrArg Reg64)
    {pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {ins : List Instr}
    {scrOut : List (Reg64 × BitVec 64)} {va vb : BitVec w.bits} {s : MachineData}
    (hins : ((match pb with
      | .imm cy =>
        (singleNonZeroByte? w (cy.setWidth 64)).bind fun (k, b8) =>
          (addAddrByteOff? a k).bind fun a' =>
            if x64AddrValid a' then
              let pre' := (addrToExprIns a').1
              let addr' := (addrToExprIns a').2.1
              let scr' := if pre'.isEmpty then scr else x64ScrKill [.r10] scr
              some (pre' ++ [x64InsI .W8 (.test (.mem addr') (immBitsOp .W8 b8))], scr')
            else none
      | _ => none) <|>
      (let pre := (addrToExprIns a).1
       let addr := (addrToExprIns a).2.1
       let scr0 := if pre.isEmpty then scr else x64ScrKill [.r10] scr
       (match pb with
        | .gpr ry => some ([x64InsI w (.test (.mem addr) (.reg (regW w ry)))], scr0)
        | .imm cy =>
          if w != Width.W64 || fitsImm32 (cy.setWidth 64) then
            some ([x64InsI w (.test (.mem addr) (immBitsOp w cy))], scr0)
          else if fitsUImm32 (cy.setWidth 64) then
            some ([x64InsI .W32 (.test (.mem addr) (immBitsOp .W32 (cy.setWidth 32)))], scr0)
          else
            let c64 := cy.setWidth 64
            let (mv, rx, scr1) :=
              if pre.isEmpty then x64MovImmScr scr0 c64
              else if scr0.any (fun p => p.1 == Reg64.r11 && p.2 == c64) then ([], .r11, scr0)
              else ([moviI .r11 c64], .r11, x64ScrPut .r11 c64 scr0)
            some (mv ++ [x64InsI w (.test (.mem addr) (.reg (regW w rx)))], scr1)
        | .vec _ => none).map fun (c, s') => (pre ++ c, s'))) = some (ins, scrOut))
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hpb_ns : ∀ r ∈ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hlv : loadVal s.dmem (.bits w.bits) (a.eval s.regs.get64) = some va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean ins) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      (if neg then CondCode.nz else .z).interp s'.status =
        (if neg then CmpOp.ne else .eq).evalBits (va &&& vb) 0#w.bits) E s := by
  have scrAfterPre (a0 : AddrArg Reg64) (s1 : MachineData)
      (h10 : (addrToExprIns a0).1.isEmpty = true → s1.regs.get64 .r10 = s.regs.get64 .r10)
      (hr1 : ∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r) :
      ScrOk x64Mach x64Scratch
        (if (addrToExprIns a0).1.isEmpty then scr else x64ScrKill [.r10] scr) s1 := by
    by_cases hem : (addrToExprIns a0).1.isEmpty = true
    · simp only [hem, ↓reduceIte]
      intro p hp
      refine ⟨(hscr p hp).1, ?_⟩
      dsimp only [x64Mach, Machine.getGpr]
      by_cases h10p : p.1 = .r10
      · rw [h10p, h10 hem, ← h10p]; exact (hscr p hp).2
      · exact (hr1 p.1 h10p).trans (hscr p hp).2
    · simp only [hem, Bool.false_eq_true, ↓reduceIte]
      intro p hp; simp only [x64ScrKill, List.mem_filter, List.contains_cons, List.contains_nil,
        Bool.or_false, Bool.not_eq_true'] at hp
      have hne : p.1 ≠ .r10 := fun he => by simp [he] at hp
      exact ⟨(hscr p hp.1).1, (hr1 p.1 hne).trans (hscr p hp.1).2⟩
  cases hnar : (match pb with
    | .imm cy =>
      (singleNonZeroByte? w (cy.setWidth 64)).bind fun (k, b8) =>
        (addAddrByteOff? a k).bind fun a' =>
          if x64AddrValid a' then
            let pre' := (addrToExprIns a').1
            let addr' := (addrToExprIns a').2.1
            let scr' := if pre'.isEmpty then scr else x64ScrKill [.r10] scr
            some (pre' ++ [x64InsI .W8 (.test (.mem addr') (immBitsOp .W8 b8))], scr')
          else none
    | _ => none) with
  | some pair0 =>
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
      simp only [Option.some.injEq, Prod.mk.injEq] at hif; rcases hif with ⟨rfl, rfl⟩
      obtain ⟨hw, hk, heq_bits⟩ := singleNonZeroByte?_iff w va cy k b8 hs
      obtain ⟨heval, hregs_eq, _⟩ := addAddrByteOff?_spec ha'
      have hbytes : k < (Ty.bits w.bits).bytes := by rcases hw with rfl | rfl | rfl <;> exact hk
      have hw' : w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
        rcases hw with rfl | rfl | rfl <;> simp [Width.bits]
      have hlv8 : loadVal s.dmem (.bits 8) (a'.eval s.regs.get64) =
          some ((va >>> (8 * k)).truncate 8) := by
        rw [heval s.regs.get64]; exact loadVal_bits_byte hw' hbytes hlv
      rw [emitClean_append]
      refine Program.wp.append (wp_addrToExpr_scr s a' (hregs_eq ▸ ha)) ?_
      rintro s1 ⟨h10, _, hr1, hm1, hz1, haddr1, _⟩
      dsimp only [addrToExpr] at haddr1
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (wp_test_mem_imm .W8 s1 _ (a'.eval s.regs.get64)
        ((va >>> (8 * k)).truncate 8) b8
        (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv8)) ?_
      rintro s2 ⟨af, rfl⟩
      refine ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1,
        scrAfterPre a' s1 h10 hr1, ?_⟩
      rw [cond_testFlags_z]; cases neg <;> simp [CmpOp.evalBits, heq_bits]
  | none =>
    rw [hnar] at hins
    simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hins
    rcases Option.map_eq_some_iff.mp hins with ⟨⟨core, scr1⟩, hcore, hmk⟩
    simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl⟩
    rw [emitClean_append]
    refine Program.wp.append (wp_addrToExpr_scr s a ha) ?_
    rintro s1 ⟨h10, _, hr1, hm1, hz1, haddr1, _⟩
    dsimp only [addrToExpr] at haddr1
    have hscr0 := scrAfterPre a s1 h10 hr1
    cases pb with
    | vec _ => simp at hcore
    | gpr ry =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hcore; rcases hcore with ⟨rfl, rfl⟩
      simp only [emitClean_cons, emitClean_nil]
      have hry10 := (ne_of_not_mem_x64Scratch (hpb_ns ry (by simp [PArg.gprs]))).1
      have hry : (s1.regs.get64 ry).setWidth w.bits = vb := by rw [hr1 ry hry10, hpb.2]
      refine Program.wp.mono (wp_test_mem_reg w s1 _ (a.eval s.regs.get64) va ry
        (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
      rintro s2 ⟨af, rfl⟩
      exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, hscr0,
        by rw [hry]; exact cond_testFlags_z va vb af neg⟩
    | imm cy =>
      rcases hpb with rfl; dsimp only at hcore; split at hcore
      · simp only [Option.some.injEq, Prod.mk.injEq] at hcore; rcases hcore with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (wp_test_mem_imm w s1 _ (a.eval s.regs.get64) va cy
          (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
        rintro s2 ⟨af, rfl⟩
        exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, hscr0,
          cond_testFlags_z va cy af neg⟩
      · rename_i hnw
        have hw64 : w = .W64 := by cases w <;> first | rfl | exact absurd rfl hnw
        subst hw64
        split at hcore
        · rename_i hu
          simp only [Option.some.injEq, Prod.mk.injEq] at hcore; rcases hcore with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          have hlv32 : loadVal s.dmem (.bits 32) (a.eval s.regs.get64) = some (va.setWidth 32) :=
            loadVal_bits_truncate (m := 64) (n := 32) (by decide) (by decide) (by decide) hlv
          refine Program.wp.mono (wp_test_mem_imm .W32 s1 _ (a.eval s.regs.get64)
            (va.setWidth 32) (cy.setWidth 32)
            (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv32)) ?_
          rintro s2 ⟨af, rfl⟩
          exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, hscr0,
            by simpa using cond_test_uimm32_z va cy af neg (by simpa using hu)⟩
        · rename_i hnu
          by_cases hem : (addrToExprIns a).1.isEmpty = true
          · simp only [hem, ↓reduceIte] at hcore hscr0
            cases hmv : x64MovImmScr scr (cy.setWidth 64) with | mk mv pair => cases pair with
              | mk rx scr2 =>
            rw [hmv] at hcore; simp only [Option.some.injEq, Prod.mk.injEq] at hcore
            rcases hcore with ⟨rfl, rfl⟩
            obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr (E := E) hmv hscr0
            rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
            rintro s2 ⟨hrx_c, hscr2, hfr2, hm2, hz2, _⟩
            have hregs2 : ∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
                s2.regs.get64 r = s1.regs.get64 r := by
              intro r hr; simp only [hem, ↓reduceIte] at hr
              exact hfr2 r fun hm => ha r hr
                (by simp only [List.mem_singleton] at hm; subst hm; exact hrx_sc)
            simp only [emitClean_cons, emitClean_nil]
            refine Program.wp.mono (wp_test_mem_reg .W64 s2 _ (a.eval s.regs.get64) va rx
              (fun {_} p => haddr1 s2.regs hregs2 p) (hm2 ▸ hm1 ▸ hlv)) ?_
            rintro s3 ⟨af, rfl⟩
            refine ⟨fun r hr => by
                rw [hfr2 r (fun hm => by
                    simp only [List.mem_singleton] at hm; subst hm; exact hr hrx_sc),
                  hr1 r (ne_of_not_mem_x64Scratch hr).1],
              hm2.trans hm1, hz2.trans hz1, hscr2, ?_⟩
            rw [hrx_c, setWidth_64_setWidth]; exact cond_testFlags_z va cy af neg
          · simp only [hem, Bool.false_eq_true, ↓reduceIte] at hcore hscr0
            have hmv11 := wp_movR11Scr (E := E) (c := cy.setWidth 64) hscr0
            dsimp only at hmv11
            by_cases hany : ((x64ScrKill [.r10] scr).any
                (fun p => p.1 == Reg64.r11 && p.2 == cy.setWidth 64)) = true
            · simp only [hany, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcore hmv11
              rcases hcore with ⟨rfl, rfl⟩
              rw [emitClean_append]
              refine Program.wp.append hmv11 ?_
              rintro s2 ⟨h11_c, hscr2, hfr2, hm2, hz2, _⟩
              have hregs2 : ∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
                  s2.regs.get64 r = s1.regs.get64 r := by
                intro r hr; simp only [hem, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hr
                rcases hr with rfl | hr
                · exact hfr2 .r10 (by simp)
                · exact hfr2 r fun hm => ha r hr
                    (by simp only [List.mem_singleton] at hm; subst hm; simp [x64Scratch])
              simp only [emitClean_cons, emitClean_nil]
              refine Program.wp.mono (wp_test_mem_reg .W64 s2 _ (a.eval s.regs.get64) va .r11
                (fun {_} p => haddr1 s2.regs hregs2 p) (hm2 ▸ hm1 ▸ hlv)) ?_
              rintro s3 ⟨af, rfl⟩
              refine ⟨fun r hr => by
                  rw [hfr2 r (fun hm => by
                      simp only [List.mem_singleton] at hm; subst hm
                      exact hr (by simp [x64Scratch])),
                    hr1 r (ne_of_not_mem_x64Scratch hr).1],
                hm2.trans hm1, hz2.trans hz1, hscr2, ?_⟩
              rw [h11_c, setWidth_64_setWidth]; exact cond_testFlags_z va cy af neg
            · simp only [hany, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hcore hmv11
              rcases hcore with ⟨rfl, rfl⟩
              have hnu' : fitsUImm32 (cy.setWidth 64) = false := Bool.eq_false_iff.mpr hnu
              simp only [moviI, hnu', Bool.false_eq_true, ↓reduceIte] at hmv11
              rw [emitClean_append]
              refine Program.wp.append hmv11 ?_
              rintro s2 ⟨h11_c, hscr2, hfr2, hm2, hz2, _⟩
              have hregs2 : ∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
                  s2.regs.get64 r = s1.regs.get64 r := by
                intro r hr; simp only [hem, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hr
                rcases hr with rfl | hr
                · exact hfr2 .r10 (by simp)
                · exact hfr2 r fun hm => ha r hr
                    (by simp only [List.mem_singleton] at hm; subst hm; simp [x64Scratch])
              simp only [emitClean_cons, emitClean_nil]
              refine Program.wp.mono (wp_test_mem_reg .W64 s2 _ (a.eval s.regs.get64) va .r11
                (fun {_} p => haddr1 s2.regs hregs2 p) (hm2 ▸ hm1 ▸ hlv)) ?_
              rintro s3 ⟨af, rfl⟩
              refine ⟨fun r hr => by
                  rw [hfr2 r (fun hm => by
                      simp only [List.mem_singleton] at hm; subst hm
                      exact hr (by simp [x64Scratch])),
                    hr1 r (ne_of_not_mem_x64Scratch hr).1],
                hm2.trans hm1, hz2.trans hz1, hscr2, ?_⟩
              rw [h11_c, setWidth_64_setWidth]; exact cond_testFlags_z va cy af neg

theorem x64Gpr_testMemScr_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {n : Nat} {neg : Bool}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)} {va vb : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hc0 : x64TestMemScr scr n neg a pb pd = some (c, clob, scrOut))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n
        x64Mach.PDstHolds s' .bool pd res ∧
        (x64Gpr.hasTestFlags = true → clob ≠ FlagMask.none →
          ∀ cc, x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc →
            x64Mach.evalCond s' cc = res) ∧
        (x64Gpr.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (x64Mach.getGpr s' rd) .bool res) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s') post := by
  unfold x64TestMemScr at hc0
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl', s''⟩, hw, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  unfold x64TestMemScrIns at hw
  have hva : x64AddrValid a = true := by
    cases hv : x64AddrValid a
    · rw [hv] at hw; simp at hw
    · rfl
  simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
  refine withWidth_elim hw fun w hn hw' => ?_; subst hn
  have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_left _ hr)
  have hpb_ns : ∀ r ∈ pb.gprs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_right _ hr)
  let wantCc : CondCode := if neg then .nz else .z
  have hccEq : ∀ cc, x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc → cc = wantCc := by
    intro cc hcc
    cases neg <;> simp only [x64Gpr, Function.comp_apply, Option.some.injEq] at hcc <;>
      exact hcc.symm
  cases pd with
  | vec _ => simp at hw'
  | gpr rd =>
    simp only [Option.bind_eq_bind] at hw'
    rcases Option.bind_eq_some_iff.mp hw' with ⟨⟨ins, scr1⟩, hins, hm⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
    refine x64_fallsTo_of_wp fun {_} _ => ?_
    rw [emitClean_append]
    refine Program.wp.append (wp_testMemCoreScr w neg scr a hins ha hpb_ns hscr hlv hpb) ?_
    rintro s1 ⟨hr1, hm1, hz1, hscr1, hst1⟩
    refine Program.wp.mono (wp_setccOnly s1 rd wantCc) ?_
    rintro s2 rfl
    refine ⟨⟨?_, (fun _ _ cc hcc => by rw [hccEq cc hcc]; exact hst1),
      (fun hz => by cases hz), hm1, ?_⟩, x64_frame_of_eq ?_ hz1 (updFlags_maskAll _ _)⟩
    · dsimp only [Machine.PDstHolds, GprHolds]
      rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hst1]
    · refine scrOk_mono hscr1 fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h =>
        hdst rd (by simp [PDst.gprs]) (h ▸ hr)
    · intro r hr
      simp only [PDst.gprs, List.cons_append, List.nil_append, List.mem_cons, not_or] at hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
        hr1 r (by
          simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false]
          exact fun h => h.elim hr.2.1 hr.2.2.1)]
  | flag cc =>
    simp only [Option.bind_eq_bind] at hw'
    by_cases hcc : (cc == wantCc) = true
    · simp only [wantCc] at hcc; simp only [hcc, ↓reduceIte] at hw'
      have hcc' : cc = wantCc := (beq_cond_iff cc wantCc).1 hcc
      rcases Option.bind_eq_some_iff.mp hw' with ⟨⟨ins, scr1⟩, hins, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (wp_testMemCoreScr w neg scr a hins ha hpb_ns hscr hlv hpb)
          fun s1 ⟨hr1, hm1, hz1, hscr1, hst1⟩ =>
            ⟨⟨by dsimp only [Machine.PDstHolds]; rw [hcc']; exact hst1,
              (fun _ _ cc' hcc'' => by rw [hccEq cc' hcc'']; exact hst1),
              (fun hz => by cases hz), hm1, hscr1⟩,
             x64_frame_of_eq hr1 hz1 (updFlags_maskAll _ _)⟩
    · simp only [wantCc] at hcc; simp [hcc] at hw'

end LeanQbe.T.Amd64
