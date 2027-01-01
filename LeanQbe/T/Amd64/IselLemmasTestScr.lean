module

public import LeanQbe.T.Amd64.IselLemmas6
import LeanQbe.T.Logic.MemLemmas

/-!
# x64 Scratch-Preserving `testOpScr?` & `testMemScr?` Proofs (`IselLemmasTestScr`)

Soundness of `x64TestOpScr` and `x64TestMemScr`, preserving `scrConsts` across `test`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T Kraken.X64

/-! ## `x64TestOpScr` & `x64TestMemScr` Soundness (`testOpScr?` / `testMemScr?`) -/

private theorem bool_ite_eq_elim {α : Type} {c : Bool} {t e v : α}
    (h : (if c = true then t else e) = v) :
    (c = true ∧ t = v) ∨ (c = false ∧ e = v) := by
  cases c
  · exact .inr ⟨rfl, h⟩
  · exact .inl ⟨rfl, h⟩

private theorem option_orElse_eq_some_elim {α : Type} {o1 o2 : Option α} {v : α}
    (h : (o1 <|> o2) = some v) : o1 = some v ∨ o2 = some v := by
  cases o1 with
  | none => exact .inr h
  | some _ => exact .inl h

private theorem not_mem_sing_of_not_scr {r r1 : Reg64} (hr : r ∉ x64Scratch)
    (hr1 : r1 ∈ x64Scratch) : r ∉ [r1] := fun hm =>
  hr ((List.mem_singleton.mp hm) ▸ hr1)

private theorem r11_mem_x64Scratch : Reg64.r11 ∈ x64Scratch :=
  List.mem_cons_of_mem _ List.mem_cons_self

private theorem x64Gpr_condOfCmp_eq (neg : Bool) {cc : CondCode}
    (hcc : x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc) :
    cc = (if neg then .nz else .z) := by
  cases neg <;> exact (Option.some.inj hcc).symm

private theorem x64Gpr_zeroExt_false : x64Gpr.zeroExtBoolCmp = true → False :=
  Bool.false_ne_true

private theorem finishTestGpr {h : x64Mach.Host} {k : Nat}
    {scrOut : List (Reg64 × BitVec 64)} {n : Nat} {neg : Bool}
    {rd : Reg64} {ci : List Instr} {va vb : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hrd : rd ∉ x64Scratch)
    (hcore : ∀ [Host] {E}, _root_.Program.wp (emitClean ci) (fun s1 =>
      (∀ r, r ∉ x64Scratch → s1.regs.get64 r = s.regs.get64 r) ∧
      s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧
      ScrOk x64Mach x64Scratch scrOut s1 ∧
      (if neg then CondCode.nz else CondCode.z).interp s1.status =
        (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n) E s) :
    x64Mach.FallsTo x64Gpr.condReads h k
      (emitClean (ci ++ setccOnlyIns rd (if neg then .nz else .z)))
      ((PDst.gpr (VReg := RegMm) (Cond := CondCode) (t := .bool) rd).gprs ++ x64Scratch)
      [] maskAll s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n
        x64Mach.PDstHolds s' .bool (.gpr rd) res ∧
        (x64Gpr.hasTestFlags = true → maskAll ≠ FlagMask.none →
          ∀ cc, x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc →
            x64Mach.evalCond s' cc = res) ∧
        (x64Gpr.zeroExtBoolCmp = true → ∀ rd',
          (PDst.gpr (VReg := RegMm) (Cond := CondCode) (t := .bool) rd) = .gpr rd' →
          AbiGprHolds (x64Mach.getGpr s' rd') .bool res) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s') post := by
  refine x64_fallsTo_of_wp fun {_} _ => ?_
  rw [emitClean_append]
  refine Program.wp.append hcore ?_
  intro s1 hs1
  refine Program.wp.mono (wp_setccOnly s1 rd (if neg then .nz else .z)) ?_
  rintro s2 rfl
  refine ⟨⟨?_, (fun _ _ cc hcc => by rw [x64Gpr_condOfCmp_eq neg hcc]; exact hs1.2.2.2.2),
    (fun hz => False.elim (x64Gpr_zeroExt_false hz)), hs1.2.1, ?_⟩,
    x64_frame_of_eq ?_ hs1.2.2.1 (updFlags_maskAll _ _)⟩
  · dsimp only [Machine.PDstHolds, GprHolds]
    rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hs1.2.2.2.2]
  · refine scrOk_mono hs1.2.2.2.1 fun r hr =>
      Reg64s.get64_set64_of_ne _ rd r _ fun heq => hrd (heq ▸ hr)
  · intro r hr
    have hnot : r ≠ rd ∧ r ∉ x64Scratch := by
      rw [PDst.gprs, List.cons_append, List.nil_append, List.mem_cons, not_or] at hr
      exact hr
    rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hnot.1), hs1.1 r hnot.2]

private theorem finishTestFlag {h : x64Mach.Host} {k : Nat}
    {scrOut : List (Reg64 × BitVec 64)} {n : Nat} {neg : Bool}
    {cc : CondCode} {ci : List Instr} {va vb : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hcc : cc = (if neg then .nz else .z))
    (hcore : ∀ [Host] {E}, _root_.Program.wp (emitClean ci) (fun s1 =>
      (∀ r, r ∉ x64Scratch → s1.regs.get64 r = s.regs.get64 r) ∧
      s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧
      ScrOk x64Mach x64Scratch scrOut s1 ∧
      (if neg then CondCode.nz else CondCode.z).interp s1.status =
        (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n) E s) :
    x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci)
      ((PDst.flag (Reg := Reg64) (VReg := RegMm) cc).gprs ++ x64Scratch) [] maskAll s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#n
        x64Mach.PDstHolds s' .bool (.flag cc) res ∧
        (x64Gpr.hasTestFlags = true → maskAll ≠ FlagMask.none →
          ∀ cc', x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc' →
            x64Mach.evalCond s' cc' = res) ∧
        (x64Gpr.zeroExtBoolCmp = true → ∀ rd',
          (PDst.flag (Reg := Reg64) (VReg := RegMm) cc) = .gpr rd' →
          AbiGprHolds (x64Mach.getGpr s' rd') .bool res) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s') post :=
  x64_fallsTo_of_wp fun {_} _ =>
    Program.wp.mono hcore fun s1 hs1 =>
      ⟨⟨by dsimp only [Machine.PDstHolds]; rw [hcc]; exact hs1.2.2.2.2,
        (fun _ _ cc' hcc' => by rw [x64Gpr_condOfCmp_eq neg hcc']; exact hs1.2.2.2.2),
        (fun hz => False.elim (x64Gpr_zeroExt_false hz)), hs1.2.1, hs1.2.2.2.1⟩,
       x64_frame_of_eq hs1.1 hs1.2.2.1 (updFlags_maskAll _ _)⟩

private theorem x64MovImmScr_scr1_head {scr scr1 : List (Reg64 × BitVec 64)} {c : BitVec 64}
    {mv : List Instr} {r1 : Reg64}
    (hmv : x64MovImmScr scr c = (mv, r1, scr1)) :
    scr1 = x64ScrPut r1 c scr := by
  dsimp only [x64MovImmScr] at hmv
  cases hf : x64ScrFind? c scr with
  | some r =>
    rw [hf] at hmv
    have h2 := Prod.mk.inj (Prod.mk.inj hmv).2
    exact h2.2.symm.trans (h2.1 ▸ rfl)
  | none =>
    rw [hf] at hmv
    have h2 := Prod.mk.inj (Prod.mk.inj hmv).2
    exact h2.2.symm.trans (h2.1 ▸ rfl)

private theorem x64MovImmScr_same_reg_val {scr scr1 scr2 : List (Reg64 × BitVec 64)}
    {c1 c2 : BitVec 64} {mv1 mv2 : List Instr} {r1 : Reg64} {s1 : MachineData}
    (hmv1 : x64MovImmScr scr c1 = (mv1, r1, scr1))
    (hmv2 : x64MovImmScr scr1 c2 = (mv2, r1, scr2))
    (hr1_sc : r1 ∈ x64Scratch)
    (hscr1 : ScrOk x64Mach x64Scratch scr1 s1) :
    c1 = c2 := by
  have hput := x64MovImmScr_scr1_head hmv1
  have hmem1 : (r1, c1) ∈ scr1 := hput ▸ List.mem_cons_self
  dsimp only [x64MovImmScr] at hmv2
  cases hf : x64ScrFind? c2 scr1 with
  | some rf =>
    rw [hf] at hmv2
    have hreq : rf = r1 := (Prod.mk.inj (Prod.mk.inj hmv2).2).1
    subst hreq
    dsimp only [x64ScrFind?] at hf
    rcases Option.map_eq_some_iff.mp hf with ⟨⟨rk, vk⟩, hfind, hmk⟩
    have hmem2 := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    have hveq : vk = c2 := beq_iff_eq.mp hpred
    dsimp only at hmk; subst hmk hveq
    exact (hscr1 _ hmem1).2.symm.trans (hscr1 _ hmem2).2
  | none =>
    rw [hf] at hmv2
    have hpick : x64ScrPick scr1 = r1 := (Prod.mk.inj (Prod.mk.inj hmv2).2).1
    rw [hput] at hpick
    dsimp only [x64ScrPut, x64ScrPick] at hpick
    rcases List.mem_cons.mp hr1_sc with rfl | hr1'
    · cases hpick
    · cases List.mem_singleton.mp hr1'
      cases hpick

private theorem wp_testRegImmScr [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (scr : List (Reg64 × BitVec 64)) (rx : Reg64) (cy vx : BitVec w.bits)
    {c : List Instr} {scrOut : List (Reg64 × BitVec 64)} {s : MachineData}
    (hrx_sc : rx ∉ x64Scratch) (hrx : (s.regs.get64 rx).setWidth w.bits = vx)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hri : (if (w == .W32 || w == .W64) && fitsUImm8 (cy.setWidth 64) then
        ([x64InsI .W8 (.test (.reg (b8 rx)) (immBitsOp .W8 (cy.setWidth 8)))], scr)
      else if w != .W64 || fitsImm32 (cy.setWidth 64) then
        ([x64InsI w (.test (.reg (regW w rx)) (immBitsOp w cy))], scr)
      else if fitsUImm32 (cy.setWidth 64) then
        ([x64InsI .W32 (.test (.reg (d rx)) (immBitsOp .W32 (cy.setWidth 32)))], scr)
      else
        let p := x64MovImmScr scr (cy.setWidth 64)
        (p.1 ++ [x64InsI w (.test (.reg (regW w rx)) (.reg (regW w p.2.1)))], p.2.2)) =
      (c, scrOut)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      ∀ neg : Bool, (if neg then CondCode.nz else CondCode.z).interp s'.status =
        (if neg then CmpOp.ne else CmpOp.eq).evalBits (vx &&& cy) 0#w.bits) E s := by
  rcases bool_ite_eq_elim hri with ⟨h8, hri⟩ | ⟨_, hri⟩
  · rcases Prod.mk.inj hri with ⟨rfl, rfl⟩
    rcases Bool.and_eq_true_iff.mp h8 with ⟨hw3264', hfit8⟩
    have hw3264 : w = .W32 ∨ w = .W64 := by
      cases w <;> first | exact .inl rfl | exact .inr rfl | cases hw3264'
    have h8le : 8 ≤ w.bits := by rcases hw3264 with rfl | rfl <;> decide
    rw [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_imm .W8 s rx (cy.setWidth 8))) ?_
    rintro s' ⟨af, rfl⟩
    refine ⟨fun _ _ => rfl, rfl, rfl, hscr, fun neg => ?_⟩
    have hva8 : (s.regs.get64 rx).setWidth 8 = vx.setWidth 8 := by
      rw [← hrx, BitVec.setWidth_setWidth_of_le _ h8le]
    rw [hva8]; exact cond_test_uimm8_z hw3264 vx cy af neg hfit8
  · rcases bool_ite_eq_elim hri with ⟨_, hri⟩ | ⟨h32, hri⟩
    · rcases Prod.mk.inj hri with ⟨rfl, rfl⟩
      rw [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_imm w s rx cy)) ?_
      rintro s' ⟨af, rfl⟩
      exact ⟨fun _ _ => rfl, rfl, rfl, hscr,
        fun neg => by rw [hrx]; exact cond_testFlags_z vx cy af neg⟩
    · have hw64 : w = .W64 := by cases w <;> first | rfl | cases h32
      subst hw64
      rcases bool_ite_eq_elim hri with ⟨hu, hri⟩ | ⟨_, hri⟩
      · rcases Prod.mk.inj hri with ⟨rfl, rfl⟩
        rw [emitClean_cons, emitClean_nil]
        refine Program.wp.mono
          (Directive.FallsTo.wp (fallsTo_test_imm .W32 s rx (cy.setWidth 32))) ?_
        rintro s' ⟨af, rfl⟩
        refine ⟨fun _ _ => rfl, rfl, rfl, hscr, fun neg => ?_⟩
        have hva32 : (s.regs.get64 rx).setWidth 32 = vx.setWidth 32 := by
          rw [← hrx, BitVec.setWidth_setWidth_of_le _ (by decide)]
        rw [hva32]
        exact cond_test_uimm32_z vx cy af neg (by rwa [BitVec.setWidth_eq] at hu)
      · cases hmv : x64MovImmScr scr (cy.setWidth 64) with
        | mk mv pair =>
          cases pair with
          | mk r1 scr1 =>
            dsimp only at hri
            rw [hmv] at hri
            rcases Prod.mk.inj hri with ⟨rfl, rfl⟩
            obtain ⟨hr1_sc, hmv_wp⟩ := wp_x64MovImmScr (E := E) hmv hscr
            rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
            rintro s1 ⟨hr1_c, hscr1, hfr1, hm1, hz1, _⟩
            rw [emitClean_cons, emitClean_nil]
            refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg .W64 s1 rx r1)) ?_
            rintro s2 ⟨af, rfl⟩
            refine ⟨fun r hr => hfr1 r (not_mem_sing_of_not_scr hr hr1_sc),
              hm1, hz1, hscr1, fun neg => ?_⟩
            have hrx1 : (s1.regs.get64 rx).setWidth 64 = vx := by
              rw [hfr1 rx (not_mem_sing_of_not_scr hrx_sc hr1_sc), hrx]
            rw [hrx1, hr1_c, setWidth_64_setWidth]
            exact cond_testFlags_z vx cy af neg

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
  cases pa with
  | vec _ => cases pb <;> cases hc
  | gpr rx =>
    cases pb with
    | vec _ => cases hc
    | gpr ry =>
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      rw [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w s rx ry)) ?_
      rintro s' ⟨af, rfl⟩
      exact ⟨fun _ _ => rfl, rfl, rfl, hscr,
        fun neg => by rw [hpa.2, hpb.2]; exact cond_testFlags_z va vb af neg⟩
    | imm cy =>
      rcases hpb with rfl
      exact wp_testRegImmScr w scr rx cy va (hargs rx List.mem_cons_self) hpa.2 hscr
        (Option.some.inj hc)
  | imm cx =>
    cases pb with
    | vec _ => cases hc
    | gpr ry =>
      rcases hpa with rfl
      refine Program.wp.mono
        (wp_testRegImmScr w scr ry cx vb (hargs ry List.mem_cons_self) hpb.2 hscr
          (Option.some.inj hc)) ?_
      rintro s' ⟨hr, hm, hz, hsc, hst⟩
      exact ⟨hr, hm, hz, hsc, fun neg => by rw [hst neg, BitVec.and_comm]⟩
    | imm cy =>
      rcases hpa with rfl; rcases hpb with rfl
      dsimp only [testDirectScrIns] at hc
      cases hmv1 : x64MovImmScr scr (cx.setWidth 64) with
      | mk mv1 p1 =>
        cases p1 with
        | mk r1 scr1 =>
          cases hmv2 : x64MovImmScr scr1 (cy.setWidth 64) with
          | mk mv2 p2 =>
            cases p2 with
            | mk r2 scr2 =>
              rw [hmv1, hmv2] at hc
              rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
              obtain ⟨hr1_sc, hmv1_wp⟩ := wp_x64MovImmScr (E := E) hmv1 hscr
              rw [List.append_assoc, emitClean_append, emitClean_append]
              refine Program.wp.append hmv1_wp ?_
              rintro s1 ⟨hr1_c, hscr1, hfr1, hm1, hz1, _⟩
              obtain ⟨hr2_sc, hmv2_wp⟩ := wp_x64MovImmScr (E := E) hmv2 hscr1
              refine Program.wp.append hmv2_wp ?_
              rintro s2 ⟨hr2_c, hscr2, hfr2, hm2, hz2, _⟩
              rw [emitClean_cons, emitClean_nil]
              refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w s2 r1 r2)) ?_
              rintro s3 ⟨af, rfl⟩
              have hr1_s2 : s2.regs.get64 r1 = cx.setWidth 64 := by
                by_cases h12 : r1 = r2
                · subst h12
                  rw [hr2_c, x64MovImmScr_same_reg_val hmv1 hmv2 hr1_sc hscr1]
                · rw [hfr2 r1 (fun hm => h12 (List.mem_singleton.mp hm)), hr1_c]
              refine ⟨fun r hr => by
                  rw [hfr2 r (not_mem_sing_of_not_scr hr hr2_sc),
                    hfr1 r (not_mem_sing_of_not_scr hr hr1_sc)],
                hm2.trans hm1, hz2.trans hz1, hscr2, fun neg => ?_⟩
              rw [hr1_s2, hr2_c, setWidth_64_setWidth, setWidth_64_setWidth]
              exact cond_testFlags_z cx cy af neg

private theorem finishTestOpBind {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (w : Width) (neg : Bool)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {ci : List Instr} {cl' : FlagMask} {s'' : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData} {post : MachineState → Prop}
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch) (hrd : rd ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hb : (testDirectScrIns scr w pa pb).bind
      (fun x => some (x.1 ++ setccOnlyIns rd (if neg then .nz else .z), maskAll, x.2)) =
      some (ci, cl', s'')) :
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
  rcases Option.bind_eq_some_iff.mp hb with ⟨⟨t, scr1⟩, ht, hm⟩
  have hm1 := Prod.mk.inj (Option.some.inj hm); have hm2 := Prod.mk.inj hm1.2
  rcases hm1 with ⟨rfl, _⟩; rcases hm2 with ⟨rfl, rfl⟩
  exact finishTestGpr hrd fun {_} {_} =>
    Program.wp.mono (wp_testDirectScr w scr ht hargs hscr hpa hpb)
      fun s1 hs1 => ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2 neg⟩

private theorem finishTestOpImmImm {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} (w : Width) (neg : Bool)
    (rd : Reg64) (cx cy : BitVec w.bits) {s : MachineData} {post : MachineState → Prop}
    (hrd : rd ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s) :
    x64Mach.FallsTo x64Gpr.condReads h k
      (emitClean [moviI rd (BitVec.ofNat 64
        ((if neg then CmpOp.ne else CmpOp.eq).evalBits (cx &&& cy) 0#w.bits).toNat)])
      ((PDst.gpr (VReg := RegMm) (Cond := CondCode) (t := .bool) rd).gprs ++ x64Scratch) []
      maskNone s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (cx &&& cy) 0#w.bits
        x64Mach.PDstHolds s' .bool (.gpr rd) res ∧
        (x64Gpr.hasTestFlags = true → maskNone ≠ FlagMask.none →
          ∀ cc, x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc →
            x64Mach.evalCond s' cc = res) ∧
        (x64Gpr.zeroExtBoolCmp = true → ∀ rd',
          (PDst.gpr (VReg := RegMm) (Cond := CondCode) (t := .bool) rd) = .gpr rd' →
          AbiGprHolds (x64Mach.getGpr s' rd') .bool res) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scr s') post := by
  refine x64_fallsTo_of_wp fun {_} _ => ?_
  rw [emitClean_cons, emitClean_nil]
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) ?_
  rintro s' rfl
  refine ⟨⟨?_, (fun _ hcl => absurd rfl hcl),
    (fun hz => False.elim (x64Gpr_zeroExt_false hz)), rfl, ?_⟩,
    x64_frame_of_eq ?_ rfl (updFlags_of_status_eq rfl _)⟩
  · dsimp only [Machine.PDstHolds, GprHolds]
    rw [Reg64s.get64_set64_same]
    cases (if neg then CmpOp.ne else CmpOp.eq).evalBits (cx &&& cy) 0#w.bits <;> rfl
  · refine scrOk_mono hscr fun r hr =>
      Reg64s.get64_set64_of_ne _ rd r _ fun heq => hrd (heq ▸ hr)
  · intro r hr
    rw [PDst.gprs, List.cons_append, List.nil_append, List.mem_cons, not_or] at hr
    exact Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1)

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
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl', s''⟩, hw, hmk⟩
  have h1 := Prod.mk.inj hmk; have h2 := Prod.mk.inj h1.2
  rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, rfl⟩
  clear hc0 hmk
  dsimp only [x64TestOpScrIns] at hw
  refine withWidth_elim hw fun w hn hw' => ?_; subst hn; clear hw
  cases pd with
  | vec _ => cases hw'
  | gpr rd =>
    have hrd : rd ∉ x64Scratch := hdst rd List.mem_cons_self
    cases pa with
    | imm cx =>
      cases pb with
      | imm cy =>
        rcases hpa with rfl; rcases hpb with rfl
        have hm1 := Prod.mk.inj (Option.some.inj hw'); have hm2 := Prod.mk.inj hm1.2
        rcases hm1 with ⟨rfl, _⟩; rcases hm2 with ⟨rfl, rfl⟩
        exact finishTestOpImmImm w neg rd cx cy hrd hscr
      | gpr _ | vec _ => exact finishTestOpBind w neg hargs hrd hscr hpa hpb hw'
    | gpr _ | vec _ => exact finishTestOpBind w neg hargs hrd hscr hpa hpb hw'
  | flag cc =>
    dsimp only at hw'
    rcases bool_ite_eq_elim hw' with ⟨hcc, hw'⟩ | ⟨_, hw'⟩
    · rcases Option.bind_eq_some_iff.mp hw' with ⟨⟨t, scr1⟩, ht, hm⟩
      have hm1 := Prod.mk.inj (Option.some.inj hm); have hm2 := Prod.mk.inj hm1.2
      rcases hm1 with ⟨rfl, _⟩; rcases hm2 with ⟨rfl, rfl⟩
      exact finishTestFlag ((beq_cond_iff cc _).1 hcc) fun {_} {_} =>
        Program.wp.mono (wp_testDirectScr w scr ht hargs hscr hpa hpb)
          fun s1 hs1 => ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2 neg⟩
    · cases hw'

private theorem scrAfterPre_ok {scr : List (Reg64 × BitVec 64)} {s s1 : MachineData}
    (a0 : AddrArg Reg64) (hscr : ScrOk x64Mach x64Scratch scr s)
    (h10 : (addrToExprIns a0).1.isEmpty = true → s1.regs.get64 .r10 = s.regs.get64 .r10)
    (hr1 : ∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r) :
    ScrOk x64Mach x64Scratch
      (if (addrToExprIns a0).1.isEmpty then scr else x64ScrKill [.r10] scr) s1 := by
  cases hem : (addrToExprIns a0).1.isEmpty with
  | true =>
    rw [ite_eq_left rfl]
    intro p hp
    refine ⟨(hscr p hp).1, ?_⟩
    dsimp only [x64Mach, Machine.getGpr]
    by_cases h10p : p.1 = .r10
    · rw [h10p, h10 hem, ← h10p]; exact (hscr p hp).2
    · exact (hr1 p.1 h10p).trans (hscr p hp).2
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    rintro ⟨pr, pv⟩ hp
    have hfilt := List.mem_filter.mp hp
    have hne : pr ≠ .r10 := fun he => by
      have hbad := hfilt.2
      rw [he] at hbad; cases hbad
    exact ⟨(hscr _ hfilt.1).1, (hr1 pr hne).trans (hscr _ hfilt.1).2⟩

private theorem wp_testMemR11 [Host] {E : Int64 → MachineData → Prop} (neg : Bool)
    (a : AddrArg Reg64) (cy va : BitVec 64) (s s1 : MachineData)
    {mv : List Instr} {scr2 : List (Reg64 × BitVec 64)}
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hem : (addrToExprIns a).1.isEmpty = false)
    (hr1 : ∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r)
    (hm1 : s1.dmem = s.dmem) (hz1 : s1.zmms = s.zmms)
    (haddr1 : ∀ (regs' : Reg64s),
      (∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
        regs'.get64 r = s1.regs.get64 r) →
      ∀ [Kraken.Labels] (p : Std.Rco Int64),
        (@AddrExpr.interp _ ⟨.W64⟩ (addrToExprIns a).2.1 regs' p).zeroExtend 64 =
          a.eval s.regs.get64)
    (hlv : loadVal s.dmem (.bits 64) (a.eval s.regs.get64) = some va)
    (hmv : _root_.Program.wp (emitClean mv) (fun s2 =>
      s2.regs.get64 .r11 = cy.setWidth 64 ∧ ScrOk x64Mach x64Scratch scr2 s2 ∧
      (∀ r, r ∉ [Reg64.r11] → s2.regs.get64 r = s1.regs.get64 r) ∧
      s2.dmem = s1.dmem ∧ s2.zmms = s1.zmms ∧ s2.status = s1.status) E s1) :
    _root_.Program.wp (emitClean (mv ++ [x64InsI .W64 (.test (.mem (addrToExprIns a).2.1)
        (.reg (regW .W64 .r11)))]))
      (fun s' =>
        (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
        s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        ScrOk x64Mach x64Scratch scr2 s' ∧
        (if neg then CondCode.nz else .z).interp s'.status =
          (if neg then CmpOp.ne else .eq).evalBits (va &&& cy) 0#64) E s1 := by
  rw [emitClean_append]
  refine Program.wp.append hmv ?_
  rintro s2 ⟨h11_c, hscr2, hfr2, hm2, hz2, _⟩
  have hregs2 : ∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
      s2.regs.get64 r = s1.regs.get64 r := by
    intro r hr
    rw [ite_eq_right (Bool.eq_false_iff.mp hem)] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hfr2 .r10 (fun hm => by cases List.mem_singleton.mp hm)
    · exact hfr2 r (not_mem_sing_of_not_scr (ha r hr) r11_mem_x64Scratch)
  rw [emitClean_cons, emitClean_nil]
  refine Program.wp.mono (wp_test_mem_reg .W64 s2 _ (a.eval s.regs.get64) va .r11
    (fun {_} p => haddr1 s2.regs hregs2 p) (hm2 ▸ hm1 ▸ hlv)) ?_
  rintro s3 ⟨af, rfl⟩
  refine ⟨fun r hr => by
      rw [hfr2 r (not_mem_sing_of_not_scr hr r11_mem_x64Scratch),
        hr1 r (ne_of_not_mem_x64Scratch hr).1],
    hm2.trans hm1, hz2.trans hz1, hscr2, ?_⟩
  rw [h11_c, setWidth_64_setWidth]
  exact cond_testFlags_z va cy af neg

private theorem wp_testMemNarrow [Host] {E : Int64 → MachineData → Prop} (w : Width) (neg : Bool)
    (scr : List (Reg64 × BitVec 64)) (a : AddrArg Reg64) (cy va : BitVec w.bits)
    {ins : List Instr} {scrOut : List (Reg64 × BitVec 64)} {s : MachineData}
    (hnar : ((singleNonZeroByte? w (cy.setWidth 64)).bind fun kb =>
      (addAddrByteOff? a kb.1).bind fun a' =>
        if x64AddrValid a' then
          let pre' := (addrToExprIns a').1
          let addr' := (addrToExprIns a').2.1
          let scr' := if pre'.isEmpty then scr else x64ScrKill [.r10] scr
          some (pre' ++ [x64InsI .W8 (.test (.mem addr') (immBitsOp .W8 kb.2))], scr')
        else none) = some (ins, scrOut))
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hlv : loadVal s.dmem (.bits w.bits) (a.eval s.regs.get64) = some va) :
    _root_.Program.wp (emitClean ins) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      (if neg then CondCode.nz else .z).interp s'.status =
        (if neg then CmpOp.ne else .eq).evalBits (va &&& cy) 0#w.bits) E s := by
  rcases Option.bind_eq_some_iff.mp hnar with ⟨⟨k, b8⟩, hs, hnar2⟩
  rcases Option.bind_eq_some_iff.mp hnar2 with ⟨a', ha', hif⟩
  rcases bool_ite_eq_elim hif with ⟨_, hif⟩ | ⟨_, hif⟩
  · rcases Prod.mk.inj (Option.some.inj hif) with ⟨rfl, rfl⟩
    obtain ⟨hw, hk, heq_bits⟩ := singleNonZeroByte?_iff w va cy k b8 hs
    obtain ⟨heval, hregs_eq, _⟩ := addAddrByteOff?_spec ha'
    have hbytes : k < (Ty.bits w.bits).bytes := by rcases hw with rfl | rfl | rfl <;> exact hk
    have hw' : w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
      rcases hw with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    have hlv8 : loadVal s.dmem (.bits 8) (a'.eval s.regs.get64) =
        some ((va >>> (8 * k)).truncate 8) := by
      rw [heval s.regs.get64]; exact loadVal_bits_byte hw' hbytes hlv
    rw [emitClean_append]
    refine Program.wp.append (wp_addrToExpr_scr s a' (hregs_eq ▸ ha)) ?_
    rintro s1 ⟨h10, _, hr1, hm1, hz1, haddr1, _⟩
    dsimp only [addrToExpr] at haddr1
    rw [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (wp_test_mem_imm .W8 s1 _ (a'.eval s.regs.get64)
      ((va >>> (8 * k)).truncate 8) b8
      (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv8)) ?_
    rintro s2 ⟨af, rfl⟩
    refine ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1,
      scrAfterPre_ok a' hscr h10 hr1, ?_⟩
    rw [cond_testFlags_z]
    cases neg
    · exact decide_eq_decide.mpr heq_bits
    · exact decide_eq_decide.mpr (not_congr heq_bits)
  · cases hif

private theorem wp_testMemGpr [Host] {E : Int64 → MachineData → Prop} (w : Width) (neg : Bool)
    (scr : List (Reg64 × BitVec 64)) (a : AddrArg Reg64) (ry : Reg64) (va vb : BitVec w.bits)
    {s : MachineData}
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hry_ns : ry ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hlv : loadVal s.dmem (.bits w.bits) (a.eval s.regs.get64) = some va)
    (hry_v : (s.regs.get64 ry).setWidth w.bits = vb) :
    _root_.Program.wp (emitClean ((addrToExprIns a).1 ++
        [x64InsI w (.test (.mem (addrToExprIns a).2.1) (.reg (regW w ry)))]))
      (fun s' =>
        (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
        s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        ScrOk x64Mach x64Scratch
          (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr) s' ∧
        (if neg then CondCode.nz else .z).interp s'.status =
          (if neg then CmpOp.ne else .eq).evalBits (va &&& vb) 0#w.bits) E s := by
  rw [emitClean_append]
  refine Program.wp.append (wp_addrToExpr_scr s a ha) ?_
  rintro s1 ⟨h10, _, hr1, hm1, hz1, haddr1, _⟩
  dsimp only [addrToExpr] at haddr1
  rw [emitClean_cons, emitClean_nil]
  have hry : (s1.regs.get64 ry).setWidth w.bits = vb := by
    rw [hr1 ry (ne_of_not_mem_x64Scratch hry_ns).1, hry_v]
  refine Program.wp.mono (wp_test_mem_reg w s1 _ (a.eval s.regs.get64) va ry
    (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
  rintro s2 ⟨af, rfl⟩
  exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1,
    scrAfterPre_ok a hscr h10 hr1, by rw [hry]; exact cond_testFlags_z va vb af neg⟩

private theorem wp_testMemImm [Host] {E : Int64 → MachineData → Prop} (w : Width) (neg : Bool)
    (scr : List (Reg64 × BitVec 64)) (a : AddrArg Reg64) (cy va : BitVec w.bits)
    {ins : List Instr} {scrOut : List (Reg64 × BitVec 64)} {s : MachineData}
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hlv : loadVal s.dmem (.bits w.bits) (a.eval s.regs.get64) = some va)
    (hfb : (Option.map (fun cs => ((addrToExprIns a).1 ++ cs.1, cs.2))
      (let pre := (addrToExprIns a).1
       let addr := (addrToExprIns a).2.1
       let scr0 := if pre.isEmpty then scr else x64ScrKill [.r10] scr
       if w != Width.W64 || fitsImm32 (cy.setWidth 64) then
         some ([x64InsI w (.test (.mem addr) (immBitsOp w cy))], scr0)
       else if fitsUImm32 (cy.setWidth 64) then
         some ([x64InsI .W32 (.test (.mem addr) (immBitsOp .W32 (cy.setWidth 32)))], scr0)
       else
         let c64 := cy.setWidth 64
         let p :=
           if pre.isEmpty then x64MovImmScr scr0 c64
           else if scr0.any (fun p => p.1 == Reg64.r11 && p.2 == c64) then ([], .r11, scr0)
           else ([moviI .r11 c64], .r11, x64ScrPut .r11 c64 scr0)
         some (p.1 ++ [x64InsI w (.test (.mem addr) (.reg (regW w p.2.1)))], p.2.2))) =
      some (ins, scrOut)) :
    _root_.Program.wp (emitClean ins) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      (if neg then CondCode.nz else .z).interp s'.status =
        (if neg then CmpOp.ne else .eq).evalBits (va &&& cy) 0#w.bits) E s := by
  rcases Option.map_eq_some_iff.mp hfb with ⟨⟨core, scr1⟩, hcore, hmk⟩
  rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
  clear hfb
  rw [emitClean_append]
  refine Program.wp.append (wp_addrToExpr_scr s a ha) ?_
  rintro s1 ⟨h10, _, hr1, hm1, hz1, haddr1, _⟩
  dsimp only [addrToExpr] at haddr1
  have hscr0 := scrAfterPre_ok a hscr h10 hr1
  dsimp only at hcore
  rcases bool_ite_eq_elim hcore with ⟨_, hcore⟩ | ⟨h32, hcore⟩
  · rcases Prod.mk.inj (Option.some.inj hcore) with ⟨rfl, rfl⟩
    rw [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (wp_test_mem_imm w s1 _ (a.eval s.regs.get64) va cy
      (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
    rintro s2 ⟨af, rfl⟩
    exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, hscr0,
      cond_testFlags_z va cy af neg⟩
  · have hw64 : w = .W64 := by cases w <;> first | rfl | cases h32
    subst hw64
    rcases bool_ite_eq_elim hcore with ⟨hu, hcore⟩ | ⟨_, hcore⟩
    · rcases Prod.mk.inj (Option.some.inj hcore) with ⟨rfl, rfl⟩
      rw [emitClean_cons, emitClean_nil]
      have hlv32 : loadVal s.dmem (.bits 32) (a.eval s.regs.get64) = some (va.setWidth 32) :=
        loadVal_bits_truncate (m := 64) (n := 32) (by decide) (by decide) (by decide) hlv
      refine Program.wp.mono (wp_test_mem_imm .W32 s1 _ (a.eval s.regs.get64)
        (va.setWidth 32) (cy.setWidth 32)
        (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv32)) ?_
      rintro s2 ⟨af, rfl⟩
      exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, hscr0,
        cond_test_uimm32_z va cy af neg (by rwa [BitVec.setWidth_eq] at hu)⟩
    · cases hem : (addrToExprIns a).1.isEmpty with
      | true =>
        rw [ite_eq_left hem] at hscr0
        have hcore' : some ((x64MovImmScr scr (cy.setWidth 64)).1 ++
            [x64InsI .W64 (.test (.mem (addrToExprIns a).2.1)
              (.reg (regW .W64 (x64MovImmScr scr (cy.setWidth 64)).2.1)))],
            (x64MovImmScr scr (cy.setWidth 64)).2.2) = some (core, scr1) := by
          simpa only [hem, ↓reduceIte] using hcore
        clear hcore
        cases hmv : x64MovImmScr scr (cy.setWidth 64) with
        | mk mv pair =>
          cases pair with
          | mk rx scr2 =>
            rw [hmv] at hcore'
            rcases Prod.mk.inj (Option.some.inj hcore') with ⟨rfl, rfl⟩
            obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr (E := E) hmv hscr0
            rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
            rintro s2 ⟨hrx_c, hscr2, hfr2, hm2, hz2, _⟩
            have hregs2 : ∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
                s2.regs.get64 r = s1.regs.get64 r := by
              intro r hr; rw [ite_eq_left hem] at hr
              exact hfr2 r (not_mem_sing_of_not_scr (ha r hr) hrx_sc)
            rw [emitClean_cons, emitClean_nil]
            refine Program.wp.mono (wp_test_mem_reg .W64 s2 _ (a.eval s.regs.get64) va rx
              (fun {_} p => haddr1 s2.regs hregs2 p) (hm2 ▸ hm1 ▸ hlv)) ?_
            rintro s3 ⟨af, rfl⟩
            refine ⟨fun r hr => by
                rw [hfr2 r (not_mem_sing_of_not_scr hr hrx_sc),
                  hr1 r (ne_of_not_mem_x64Scratch hr).1],
              hm2.trans hm1, hz2.trans hz1, hscr2, ?_⟩
            rw [hrx_c, setWidth_64_setWidth]; exact cond_testFlags_z va cy af neg
      | false =>
        rw [ite_eq_right (Bool.eq_false_iff.mp hem)] at hscr0
        have hmv11 := wp_movR11Scr (E := E) (c := cy.setWidth 64) hscr0
        dsimp only at hmv11
        cases hany : ((x64ScrKill [.r10] scr).any
            (fun p => p.1 == Reg64.r11 && p.2 == cy.setWidth 64)) with
        | true =>
          have hcore' : some ([x64InsI .W64 (.test (.mem (addrToExprIns a).2.1)
              (.reg (regW .W64 .r11)))], x64ScrKill [.r10] scr) = some (core, scr1) := by
            simpa only [hem, hany, Bool.false_eq_true, ↓reduceIte, List.nil_append] using hcore
          clear hcore
          rw [ite_eq_left hany, ite_eq_left hany] at hmv11
          rcases Prod.mk.inj (Option.some.inj hcore') with ⟨rfl, rfl⟩
          exact wp_testMemR11 neg a cy va s s1 ha hem hr1 hm1 hz1 haddr1 hlv hmv11
        | false =>
          have hcore' : some ([moviI .r11 (cy.setWidth 64)] ++
              [x64InsI .W64 (.test (.mem (addrToExprIns a).2.1) (.reg (regW .W64 .r11)))],
              x64ScrPut .r11 (cy.setWidth 64) (x64ScrKill [.r10] scr)) = some (core, scr1) := by
            simpa only [hem, hany, Bool.false_eq_true, ↓reduceIte] using hcore
          clear hcore
          rw [ite_eq_right (Bool.eq_false_iff.mp hany),
            ite_eq_right (Bool.eq_false_iff.mp hany)] at hmv11
          rcases Prod.mk.inj (Option.some.inj hcore') with ⟨rfl, rfl⟩
          exact wp_testMemR11 neg a cy va s s1 ha hem hr1 hm1 hz1 haddr1 hlv hmv11

private theorem finishTestMemPd {h : x64Mach.Host} {k : Nat}
    {w : Width} {neg : Bool} {pd : PDst Reg64 RegMm CondCode .bool}
    {ci : List Instr} {cl' : FlagMask} {s'' : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData} {post : MachineState → Prop}
    {emitted? : Option (List Instr × List (Reg64 × BitVec 64))}
    (hw' : (match pd with
      | .gpr rd => do
        let (ins, s') ← emitted?
        some (ins ++ setccOnlyIns rd (if neg then .nz else .z), maskAll, s')
      | .flag cc =>
        if cc == (if neg then .nz else .z) then do
          let (ins, s') ← emitted?
          some (ins, maskAll, s')
        else none
      | .vec _ => none) = some (ci, cl', s''))
    (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hem : ∀ {ins scr1}, emitted? = some (ins, scr1) →
      ∀ [Host] {E}, _root_.Program.wp (emitClean ins) (fun s' =>
        (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
        s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
        ScrOk x64Mach x64Scratch scr1 s' ∧
        (if neg then CondCode.nz else .z).interp s'.status =
          (if neg then CmpOp.ne else .eq).evalBits (va &&& vb) 0#w.bits) E s) :
    x64Mach.FallsTo x64Gpr.condReads h k (emitClean ci) (pd.gprs ++ x64Scratch) [] cl' s
      (fun s' =>
        let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (va &&& vb) 0#w.bits
        x64Mach.PDstHolds s' .bool pd res ∧
        (x64Gpr.hasTestFlags = true → cl' ≠ FlagMask.none →
          ∀ cc, x64Gpr.condOfCmp? (if neg then .ne else .eq) = some cc →
            x64Mach.evalCond s' cc = res) ∧
        (x64Gpr.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (x64Mach.getGpr s' rd) .bool res) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch s'' s') post := by
  cases pd with
  | vec _ => cases hw'
  | gpr rd =>
    rcases Option.bind_eq_some_iff.mp hw' with ⟨⟨ins, scr1⟩, hins, hm⟩
    have hm1 := Prod.mk.inj (Option.some.inj hm); have hm2 := Prod.mk.inj hm1.2
    rcases hm1 with ⟨rfl, _⟩; rcases hm2 with ⟨rfl, rfl⟩
    exact finishTestGpr (hdst rd List.mem_cons_self) (hem hins)
  | flag cc =>
    dsimp only at hw'
    rcases bool_ite_eq_elim hw' with ⟨hcc, hw'⟩ | ⟨_, hw'⟩
    · rcases Option.bind_eq_some_iff.mp hw' with ⟨⟨ins, scr1⟩, hins, hm⟩
      have hm1 := Prod.mk.inj (Option.some.inj hm); have hm2 := Prod.mk.inj hm1.2
      rcases hm1 with ⟨rfl, _⟩; rcases hm2 with ⟨rfl, rfl⟩
      exact finishTestFlag ((beq_cond_iff cc _).1 hcc) (hem hins)
    · cases hw'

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
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl', s''⟩, hw, hmk⟩
  have h1 := Prod.mk.inj hmk; have h2 := Prod.mk.inj h1.2
  rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, rfl⟩
  clear hc0 hmk
  unfold x64TestMemScrIns at hw
  cases hv : x64AddrValid a with
  | false => rw [hv] at hw; cases hw
  | true =>
    rw [hv, Bool.not_true, ite_eq_right Bool.false_ne_true] at hw
    clear hv
    refine withWidth_elim hw fun w hn hw' => ?_; subst hn; clear hw
    have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_left _ hr)
    have hpb_ns : ∀ r ∈ pb.gprs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_right _ hr)
    clear hregs
    refine finishTestMemPd hw' hdst fun {ins scr1} hins {_} {_} => ?_
    cases pb with
    | vec _ => cases hins
    | gpr ry =>
      rcases option_orElse_eq_some_elim hins with hnar | hfb
      · cases hnar
      · rcases Prod.mk.inj (Option.some.inj hfb) with ⟨rfl, rfl⟩
        exact wp_testMemGpr w neg scr a ry va vb ha (hpb_ns ry List.mem_cons_self) hscr hlv hpb.2
    | imm cy =>
      rcases hpb with rfl
      rcases option_orElse_eq_some_elim hins with hnar | hfb
      · exact wp_testMemNarrow w neg scr a cy va hnar ha hscr hlv
      · exact wp_testMemImm w neg scr a cy va ha hscr hlv hfb

end LeanQbe.T.Amd64
