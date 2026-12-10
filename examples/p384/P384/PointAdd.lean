import P384.PointAddProceed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192

open Std.ExtHashMap (sep_lift_right)
open Kraken (WellFormedLayout Labels)
open Kraken.X64
open Kraken.X64.Stack
open P384.MontCommon
open P384.OrdInstrRules
open P384.AvxRules
open P384.PointCommon
open P384.PointDouble
open P384.PointAddAffine
open P384.PointAddProceed

namespace P384.PointAdd

private theorem step_or_r14 {L : Labels} {prog : Program} [WellFormedLayout prog] {k : Nat} {src : Reg64}
    (hd : prog[k]? = some (.instr (.regular .W64 .W64
      (.or (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low src .W64)))))))
    {s : MachineData} {v14 vsrc : BitVec 64} {post : @Post MachineState}
    (h14 : s.regs.get64 .r14 = v14) (hsrc : s.regs.get64 src = vsrc)
    (hk : ∀ (g : Reg64s) (st : StatusFlags),
      g.get64 .r14 = v14 ||| vsrc →
      (∀ r : Reg64, r ≠ .r14 → g.get64 r = s.regs.get64 r) →
      g.rsp = s.regs.rsp →
      st.zf = ((v14 ||| vsrc) == 0#64) →
      Eventually (step1 prog.toExecutable L) post ⟨{ s with regs := g, status := st }, prog.toExecutable.addrOf (k + 1)⟩) :
    Eventually (step1 prog.toExecutable L) post ⟨s, prog.toExecutable.addrOf k⟩ := by
  refine step_or_rr hd fun st hzf => ?_
  rw [h14, hsrc] at hzf ⊢
  exact hk _ st (get64_set64_self _ _ _) (fun r hr => get64_set64_ne _ hr.symm _) rfl hzf

private theorem owned624_add8_eq (sp : BitVec 64) :
    let sp_b := sp - 1016#64
    let sp_d := sp - 392#64
    Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d - 8#64) =
      Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
      Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
      Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
      Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
      Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64) := by
  dsimp only
  generalize hsp_b : sp - 1016#64 = sp_b
  generalize hsp_d : sp - 392#64 = sp_d
  have h48 {n : Nat} (a off : BitVec 64) (hn : 48 < n) (hb : n ≤ 2 ^ 64) :
      Owned n (a + off) = Owned 48 (a + off) ⋆ Owned (n - 48) (a + (off + 48#64)) := by
    have h := Owned.split 48 (n - 48) (a + off) (by omega)
    rw [Nat.add_sub_cancel' (by omega), show BitVec.ofNat 64 48 = 48#64 from rfl, BitVec.add_assoc] at h
    exact h
  have hmerge := Owned.split 624 8 (sp_b - 8#64) (by omega)
  rw [show (sp_b - 8#64) + BitVec.ofNat 64 624 = sp_d - 8#64 by grind] at hmerge
  rw [← hmerge,
      show (624 + 8 : Nat) = 8 + 624 from rfl, Owned.split 8 624 _ (by omega),
      show BitVec.ofNat 64 8 = 8#64 from rfl, BitVec.sub_add_cancel,
      show (624 : Nat) = 48 + 576 from rfl, Owned.split 48 576 _ (by omega),
      show BitVec.ofNat 64 48 = 48#64 from rfl]
  simp (disch := omega) only [h48, Nat.reduceSub, BitVec.reduceAdd]
  ac_rfl

theorem point_add_core {L : Labels} {prog : Program} [WellFormedLayout prog] [Fact p.Prime] {k k_dbl : Nat}
    {v : FieldVariant} {lp : PointAddLabels} {ld0 ld1 ld3 : Label} {lpoly llone ra : Int64}
    (hk     : (prog.drop k).take (pointAddProg v lp).length = pointAddProg v lp)
    (hk_dbl : (prog.drop k_dbl).take (pointDoubleProg v ld0 ld1 lp.dblShort ld3).length = pointDoubleProg v ld0 ld1 lp.dblShort ld3)
    (ops    : FieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    {t : MachineData} {raw1 raw2 old : RawJacobianPoint} {P Q : JacobianPoint}
    {P_io R_in1 R_in2 R_out : DataMem → Prop}
    (hrep1 : JacobianRep raw1 P) (hrep2 : JacobianRep raw2 Q)
    (haligned : EntryAligned t) (hdf : t.df = false)
    (hmem : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
      (Reserve 1024 t.regs.rsp.toBitVec ⋆ (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ P_io)))
    (hp_in1 : ∀ m0, P_io m0 → m0 =⋆ JacAt t.regs.rsi.toBitVec raw1 ⋆ R_in1)
    (hp_in2 : ∀ m0, P_io m0 → m0 =⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R_in2)
    (hp_out : ∀ m0, P_io m0 → m0 =⋆ JacAt t.regs.rdi.toBitVec old ⋆ R_out)
    (hl_proc : L.label? lp.proceed  = prog.toExecutable.labels.label? lp.proceed  := by rfl)
    (hl_dbl  : L.label? lp.double   = prog.toExecutable.labels.label? lp.double   := by rfl)
    (hl_done : L.label? lp.done     = prog.toExecutable.labels.label? lp.done     := by rfl)
    (hl_dsh  : L.label? lp.dblShort = prog.toExecutable.labels.label? lp.dblShort := by rfl) :
    Eventually (step1 prog.toExecutable L)
      (fun st =>
        st.pc = ra ∧
        ∃ res : RawJacobianPoint,
          JacobianRep res (P + Q) ∧
          st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧
          st.data.df = false ∧
          SysV.SavedRegs t st.data ∧
          st.data.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆
            (Reserve 1024 t.regs.rsp.toBitVec ⋆
              (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
                JacAt t.regs.rdi.toBitVec res ⋆ R_out)))
      ⟨t, prog.toExecutable.addrOf k⟩ := by
  let sp := t.regs.rsp.toBitVec
  let sp_b := sp - 1016#64
  have hX1c : raw1.X.Canonical := hrep1.1
  have hY1c : raw1.Y.Canonical := hrep1.2.1
  have hZ1c : raw1.Z.Canonical := hrep1.2.2.1
  have hX2c : raw2.X.Canonical := hrep2.1
  have hY2c : raw2.Y.Canonical := hrep2.2.1
  have hZ2c : raw2.Z.Canonical := hrep2.2.2.1
  let hstep (i : Nat) (hi : i < 355 := by omega) := pointAddProg_get hk i hi
  let hstep2 (a b : Nat) (hi : a + b < 355 := by omega) :
      prog[k + a + b]? = some (pointAddDir v lp (a + b) (AsmE.point_add_nohw[a + b]'hi)) := by
    rw [Nat.add_assoc]; exact pointAddProg_get hk (a + b) hi
  have hl_proc' : L.label? lp.proceed = some (prog.toExecutable.addrOf (k + 158)) :=
    hl_proc.trans (Kraken.label?_of_getElem? (hstep 158))
  have hl_dbl' : L.label? lp.double = some (prog.toExecutable.addrOf (k + 152)) :=
    hl_dbl.trans (Kraken.label?_of_getElem? (hstep 152))
  have hl_done' : L.label? lp.done = some (prog.toExecutable.addrOf (k + 344)) :=
    hl_done.trans (Kraken.label?_of_getElem? (hstep 344))
  have hl_dsh' : L.label? lp.dblShort = some (prog.toExecutable.addrOf (k_dbl + 9)) :=
    hl_dsh.trans (Kraken.label?_of_getElem? (pointDoubleProg_get hk_dbl 9 (by omega)))
  have halign_b : sp_b.toNat % 16 = 0 := aligned16_of_sub (n := 1016) haligned (by decide) (by decide)
  rw [reserve1024_eq sp] at hmem
  rw [show k = k + 0 from rfl]
  refine step_label (hstep 0) ?_; step_next
  refine step_fragment_slice
    (sub := push6CalleeSavedProg) (k := k + 1) (k' := k + 7)
    (push6_callee_saved_spec)
    (by ecancel using hmem)
    ?_
    (by rw [show push6CalleeSavedProg.length = 6 from rfl])
    (slice_of_slice hk (sub := push6CalleeSavedProg) (off := 1) rfl (by rw [pointAddProg_len]; decide))
  rintro s_p ⟨m_p, rfl, hm_p⟩
  refine step_sub_ri (hstep 7) ?_; intro _; step_next
  refine step_label (hstep 8) ?_; step_next
  have hrsp_b : ((t.regs.set64 .rsp (t.regs.rsp.toBitVec - 48#64)).set64 .rsp
      ((t.regs.set64 .rsp (t.regs.rsp.toBitVec - 48#64)).get64 .rsp - (968 : Int64).toBitVec)).rsp.toBitVec = sp_b := by
    dsimp only [Reg64s.set64, Reg64s.get64, UInt64.toBitVec_ofBitVec, sp_b, sp]
    rw [show (968 : Int64).toBitVec = 968#64 from rfl, BitVec.sub_sub]; rfl
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 96#64) (a2 := sp_b + 144#64) (a3 := sp_b + 192#64) (a4 := sp_b + 240#64) (a5 := sp_b + 288#64)
    (by ecancel using hm_p) with ⟨s96, s144, s192, s240, s288, hm_p1⟩
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 336#64) (a2 := sp_b + 384#64) (a3 := sp_b + 432#64) (a4 := sp_b + 480#64) (a5 := sp_b + 528#64)
    (by ecancel using hm_p1) with ⟨s336, s384, s432, s480, s528, hm_p2⟩
  rcases owned48_to_limbs6_5
    (a1 := sp_b + 576#64) (a2 := sp_b + 624#64) (a3 := sp_b + 672#64) (a4 := sp_b + 720#64) (a5 := sp_b + 768#64)
    (by ecancel using hm_p2) with ⟨s576, s624, s672, s720, s768, hm_p3⟩
  rcases owned48_to_limbs6 (a := sp_b + 816#64) (by ecancel using hm_p3) with ⟨s816, hm_p4⟩
  rcases owned48_to_limbs6 (a := sp_b + 864#64) (by ecancel using hm_p4) with ⟨s864, hm_p5⟩
  rcases owned48_to_limbs6 (a := sp_b + 912#64) (by ecancel using hm_p5) with ⟨s912, hm0⟩
  refine step_copy48_u_to_a_ro (k := k + 9) (src := .rsi) (so := 0) (db := 672) (doff := 0)
    (hstep2 9 0) (hstep2 9 1) (hstep2 9 2) (hstep2 9 3) (hstep2 9 4) (hstep2 9 5) (x := raw1.X) (P_io := P_io)
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 0).toBitVec = 672#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 0).toBitVec = 672#64 from rfl]; ecancel using hm0)
    (by intro _ h; dsimp_regs; rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; ecancel using h1) ?_
  intro mc1 hmc1; step_next; rw [hrsp_b, show ((672 : Int64) + 0).toBitVec = 672#64 from rfl] at hmc1
  refine step_copy48_u_to_a_ro (k := k + 15) (src := .rsi) (so := 48) (db := 672) (doff := 48)
    (hstep2 15 0) (hstep2 15 1) (hstep2 15 2) (hstep2 15 3) (hstep2 15 4) (hstep2 15 5) (x := raw1.Y) (P_io := P_io)
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 48).toBitVec = 720#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 48).toBitVec = 720#64 from rfl]; ecancel using hmc1)
    (by intro _ h; dsimp_regs; rw [show (48 : Int64).toBitVec = 48#64 from rfl]
        have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; ecancel using h1) ?_
  intro mc2 hmc2; step_next; rw [hrsp_b, show ((672 : Int64) + 48).toBitVec = 720#64 from rfl] at hmc2
  refine step_copy48_u_to_a_ro (k := k + 21) (src := .rsi) (so := 96) (db := 672) (doff := 96)
    (hstep2 21 0) (hstep2 21 1) (hstep2 21 2) (hstep2 21 3) (hstep2 21 4) (hstep2 21 5) (x := raw1.Z) (P_io := P_io)
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 96).toBitVec = 768#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((672 : Int64) + 96).toBitVec = 768#64 from rfl]; ecancel using hmc2)
    (by intro _ h; dsimp_regs; rw [show (96 : Int64).toBitVec = 96#64 from rfl]
        have h1 := hp_in1 _ h; dsimp only [JacAt] at h1; ecancel using h1) ?_
  intro mc3 hmc3; step_next; rw [hrsp_b, show ((672 : Int64) + 96).toBitVec = 768#64 from rfl] at hmc3
  refine step_movdqa_rr (hstep 27) ?_; step_next
  refine step_por_rr (hstep 28) ?_; step_next
  refine step_por_rr (hstep 29) ?_; step_next
  let z1_or := ((raw1.Z.l1 ++ raw1.Z.l0) ||| (raw1.Z.l3 ++ raw1.Z.l2)) ||| (raw1.Z.l5 ++ raw1.Z.l4)
  refine abstract_zmms fun zm1 hzm1 => ?_
  have hzm1_5 : zm1.get (.xmm .mm5) = z1_or := by rw [hzm1]; xmm_rw
  clear hzm1
  refine step_copy48_u_to_a_ro (k := k + 30) (src := .rdx) (so := 0) (db := 816) (doff := 0)
    (hstep2 30 0) (hstep2 30 1) (hstep2 30 2) (hstep2 30 3) (hstep2 30 4) (hstep2 30 5) (x := raw2.X) (P_io := P_io)
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 0).toBitVec = 816#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 0).toBitVec = 816#64 from rfl]; ecancel using hmc3)
    (by intro _ h; dsimp_regs; rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
        have h1 := hp_in2 _ h; dsimp only [JacAt] at h1; ecancel using h1) ?_
  intro mc4 hmc4; step_next; rw [hrsp_b, show ((816 : Int64) + 0).toBitVec = 816#64 from rfl] at hmc4
  refine step_copy48_u_to_a_ro (k := k + 36) (src := .rdx) (so := 48) (db := 816) (doff := 48)
    (hstep2 36 0) (hstep2 36 1) (hstep2 36 2) (hstep2 36 3) (hstep2 36 4) (hstep2 36 5) (x := raw2.Y) (P_io := P_io)
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 48).toBitVec = 864#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 48).toBitVec = 864#64 from rfl]; ecancel using hmc4)
    (by intro _ h; dsimp_regs; rw [show (48 : Int64).toBitVec = 48#64 from rfl]
        have h1 := hp_in2 _ h; dsimp only [JacAt] at h1; ecancel using h1) ?_
  intro mc5 hmc5; step_next; rw [hrsp_b, show ((816 : Int64) + 48).toBitVec = 864#64 from rfl] at hmc5
  refine step_copy48_u_to_a_ro (k := k + 42) (src := .rdx) (so := 96) (db := 816) (doff := 96)
    (hstep2 42 0) (hstep2 42 1) (hstep2 42 2) (hstep2 42 3) (hstep2 42 4) (hstep2 42 5) (x := raw2.Z) (P_io := P_io)
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 96).toBitVec = 912#64 from rfl]; exact aligned16_add halign_b (by decide))
    (by dsimp only; rw [hrsp_b, show ((816 : Int64) + 96).toBitVec = 912#64 from rfl]; ecancel using hmc5)
    (by intro _ h; dsimp_regs; rw [show (96 : Int64).toBitVec = 96#64 from rfl]
        have h1 := hp_in2 _ h; dsimp only [JacAt] at h1; ecancel using h1) ?_
  intro mc6 hmc6; step_next; rw [hrsp_b, show ((816 : Int64) + 96).toBitVec = 912#64 from rfl] at hmc6
  refine step_movdqa_rr (hstep 48) ?_; step_next
  refine step_por_rr (hstep 49) ?_; step_next
  refine step_por_rr (hstep 50) ?_; step_next
  let z2_or := ((raw2.Z.l1 ++ raw2.Z.l0) ||| (raw2.Z.l3 ++ raw2.Z.l2)) ||| (raw2.Z.l5 ++ raw2.Z.l4)
  refine abstract_zmms fun zm2 hzm2 => ?_
  have hzm2_5 : zm2.get (.xmm .mm5) = z1_or := by rw [hzm2]; xmm_rw; exact hzm1_5
  have hzm2_4 : zm2.get (.xmm .mm4) = z2_or := by rw [hzm2]; xmm_rw
  clear hzm2
  refine step_sse_is_zero_mask (k := k + 51) (Or.inr rfl)
    (hstep2 51 0) (hstep2 51 1) (hstep2 51 2) (hstep2 51 3) (hstep2 51 4) (hstep2 51 5) (hstep2 51 6)
    hzm2_5 ?_
  intro zm3 hzm3_5 hzm3_o; step_next
  have hzm3_4 : zm3.get (.xmm .mm4) = z2_or := (hzm3_o .mm4 (by decide) (by decide)).trans hzm2_4
  refine step_sse_is_zero_mask (k := k + 58) (Or.inl rfl)
    (hstep2 58 0) (hstep2 58 1) (hstep2 58 2) (hstep2 58 3) (hstep2 58 4) (hstep2 58 5) (hstep2 58 6)
    hzm3_4 ?_
  intro zm4 hzm4_4 hzm4_o; step_next
  have hzm4_5 : zm4.get (.xmm .mm5) = if (z1_or == 0#128) then BitVec.allOnes 128 else 0#128 :=
    (hzm4_o .mm5 (by decide) (by decide)).trans hzm3_5
  refine step_movq_r64_xmm (hstep 65) ?_; step_next
  refine step_movq_r64_xmm (hstep 66) ?_; step_next
  refine abstract_zmms fun zm_p hzmp => ?_
  let c1 := decide (raw1.Z = .zero)
  let c2 := decide (raw2.Z = .zero)
  have hzp0 : (zm_p.get (.xmm .mm0)).take 64 = t.regs.rdi.toBitVec := by
    rw [hzmp]; xmm_rw; rw [take64_zeroExtend64_128]; rfl
  have hzp1 : (zm_p.get (.xmm .mm1)).take 64 = t.regs.rsi.toBitVec := by
    rw [hzmp]; xmm_rw; rw [take64_zeroExtend64_128]; rfl
  have hzp5 : zm_p.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    rw [hzmp]; xmm_rw; rw [hzm4_5,
      show (z1_or == 0#128) = c1 by
        apply Bool.eq_iff_iff.mpr; simpa only [c1, beq_iff_eq, decide_eq_true_eq] using EccAlgebra.limbs6_or_w128_eq_zero_iff raw1.Z]
  have hzp4 : zm_p.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    rw [hzmp]; xmm_rw; rw [hzm4_4,
      show (z2_or == 0#128) = c2 by
        apply Bool.eq_iff_iff.mpr; simpa only [c2, beq_iff_eq, decide_eq_true_eq] using EccAlgebra.limbs6_or_w128_eq_zero_iff raw2.Z]
  clear hzmp
  refine step_load_sqr_stack_out (k := k + 67) ops.toAffineFieldOps (oa := 912) (od := 240) (oabv := 912#64) (odbv := 240#64) rfl rfl
    (hstep2 67 0) (hstep2 67 1) (hstep2 67 2) (hstep2 67 3) (hstep2 67 4) (hstep2 67 5) (hstep2 67 6) (hstep2 67 7)
    hZ2c (by dsimp only; rw [hrsp_b]; ecancel using hmc6) ?_
  intro Z2Z2 s1 hZ2Z2c hZ2Z2m _ hs1_sp hs1_df hs1_z hm1
  step_rsp hs1_sp_bv hs1_sp hrsp_b hm1
  refine step_load_sqr_stack_out (k := k + 75) ops.toAffineFieldOps (oa := 768) (od := 144) (oabv := 768#64) (odbv := 144#64) rfl rfl
    (hstep2 75 0) (hstep2 75 1) (hstep2 75 2) (hstep2 75 3) (hstep2 75 4) (hstep2 75 5) (hstep2 75 6) (hstep2 75 7)
    hZ1c (by rw [hs1_sp_bv]; ecancel using hm1) ?_
  intro Z1Z1 s2 hZ1Z1c hZ1Z1m _ hs2_sp hs2_df hs2_z hm2
  step_rsp hs2_sp_bv hs2_sp hs1_sp_bv hm2
  refine step_mul_mont_stack_out (k := k + 83) ops.toAffineFieldOps hv (oa := 240) (ob := 912) (od := 432)
    (oabv := 240#64) (obbv := 912#64) (odbv := 432#64) rfl rfl rfl
    (hstep2 83 0) (hstep2 83 1) (hstep2 83 2) (hstep2 83 3) (hstep2 83 4)
    hZ2Z2c hZ2c (by rw [hs2_sp_bv]; ecancel using hm2) ?_
  intro Z2Z2Z2 s3 hZ23c hZ23m _ hs3_sp _ _ hs3_df hs3_z hm3
  step_rsp hs3_sp_bv hs3_sp hs2_sp_bv hm3
  refine step_mul_mont_stack_out (k := k + 88) ops.toAffineFieldOps hv (oa := 144) (ob := 768) (od := 480)
    (oabv := 144#64) (obbv := 768#64) (odbv := 480#64) rfl rfl rfl
    (hstep2 88 0) (hstep2 88 1) (hstep2 88 2) (hstep2 88 3) (hstep2 88 4)
    hZ1Z1c hZ1c (by rw [hs3_sp_bv]; ecancel using hm3) ?_
  intro Z1Z1Z1 s4 hZ13c hZ13m _ hs4_sp _ _ hs4_df hs4_z hm4
  step_rsp hs4_sp_bv hs4_sp hs3_sp_bv hm4
  refine step_mul_mont_stack_in (k := k + 93) ops.toAffineFieldOps hv (oa := 432) (ob := 720) (oabv := 432#64) (obbv := 720#64) rfl rfl
    (hstep2 93 0) (hstep2 93 1) (hstep2 93 2) (hstep2 93 3) (hstep2 93 4)
    hZ23c hY1c (by rw [hs4_sp_bv]; ecancel using hm4) ?_
  intro S1 s5 hS1c hS1m _ hs5_sp _ _ hs5_df hs5_z hm5
  step_rsp hs5_sp_bv hs5_sp hs4_sp_bv hm5
  refine step_mul_mont_stack_in (k := k + 98) ops.toAffineFieldOps hv (oa := 480) (ob := 864) (oabv := 480#64) (obbv := 864#64) rfl rfl
    (hstep2 98 0) (hstep2 98 1) (hstep2 98 2) (hstep2 98 3) (hstep2 98 4)
    hZ13c hY2c (by rw [hs5_sp_bv]; ecancel using hm5) ?_
  intro S2 s6 hS2c hS2m hS2_rl hs6_sp _ _ hs6_df hs6_z hm6
  step_rsp hs6_sp_bv hs6_sp hs5_sp_bv hm6
  refine step_sub_from_stack_out (k := k + 103) ops.toAffineFieldOps (ob := 432) (od := 192) (obbv := 432#64) (odbv := 192#64) rfl rfl
    (hstep2 103 0) (hstep2 103 1) (hstep2 103 2)
    hS2c hS1c hS2_rl (by rw [hs6_sp_bv]; ecancel using hm6) ?_
  intro R_v s7 hRc hRm hR_rl hs7_sp hs7_df hs7_z hm7
  step_rsp hs7_sp_bv hs7_sp hs6_sp_bv hm7
  have hs7_z_eq : s7.zmms = zm_p := by rw [hs7_z, hs6_z, hs5_z, hs4_z, hs3_z, hs2_z, hs1_z]
  let R_or : BitVec 64 := R_v.l0 ||| R_v.l1 ||| R_v.l2 ||| R_v.l3 ||| R_v.l4 ||| R_v.l5
  have hR_l0 : s7.regs.get64 .r14 = R_v.l0 := by rw [← hR_rl]; rfl
  have hR_l1 : s7.regs.get64 .r15 = R_v.l1 := by rw [← hR_rl]; rfl
  have hR_l2 : s7.regs.get64 .r8  = R_v.l2 := by rw [← hR_rl]; rfl
  have hR_l3 : s7.regs.get64 .r9  = R_v.l3 := by rw [← hR_rl]; rfl
  have hR_l4 : s7.regs.get64 .r10 = R_v.l4 := by rw [← hR_rl]; rfl
  have hR_l5 : s7.regs.get64 .r11 = R_v.l5 := by rw [← hR_rl]; rfl
  refine step_or_r14 (hstep 106) hR_l0 hR_l1 fun gr1 _ hgr1_14 hgr1_o hgr1_sp _ => ?_; step_next
  refine step_movdqa_rr (hstep 107) ?_; step_next
  refine step_or_r14 (hstep 108) hgr1_14 (by rw [hgr1_o .r8 (by decide), hR_l2])
    fun gr2 _ hgr2_14 hgr2_o hgr2_sp _ => ?_; step_next
  refine step_or_r14 (hstep 109) hgr2_14 (by rw [hgr2_o .r9 (by decide), hgr1_o .r9 (by decide), hR_l3])
    fun gr3 _ hgr3_14 hgr3_o hgr3_sp _ => ?_; step_next
  refine step_or_r14 (hstep 110) hgr3_14 (by rw [hgr3_o .r10 (by decide), hgr2_o .r10 (by decide), hgr1_o .r10 (by decide), hR_l4])
    fun gr4 _ hgr4_14 hgr4_o hgr4_sp _ => ?_; step_next
  refine step_or_r14 (hstep 111) hgr4_14 (by rw [hgr4_o .r11 (by decide), hgr3_o .r11 (by decide), hgr2_o .r11 (by decide), hgr1_o .r11 (by decide), hR_l5])
    fun gr5 _ hgr5_14 _ hgr5_sp _ => ?_; step_next
  refine step_por_rr (hstep 112) ?_; step_next
  refine step_movq_r64_xmm (hstep 113) ?_; step_next
  have hgr5_sp_bv : gr5.rsp.toBitVec = sp_b := by
    rw [hgr5_sp, hgr4_sp, hgr3_sp, hgr2_sp, hgr1_sp]; exact hs7_sp_bv
  refine abstract_zmms fun zm_r hzmr => ?_
  have hzr0 : (zm_r.get (.xmm .mm0)).take 64 = t.regs.rdi.toBitVec := by
    rw [hzmr]; xmm_rw; rw [hs7_z_eq]; exact hzp0
  have hzr1 : (zm_r.get (.xmm .mm1)).take 64 = t.regs.rsi.toBitVec := by
    rw [hzmr]; xmm_rw; rw [hs7_z_eq]; exact hzp1
  have hzr5 : zm_r.get (.xmm .mm5) = if c1 then BitVec.allOnes 128 else 0#128 := by
    rw [hzmr]; xmm_rw; rw [hs7_z_eq]; exact hzp5
  have hzr4 : zm_r.get (.xmm .mm4) = if c2 then BitVec.allOnes 128 else 0#128 := by
    rw [hzmr]; xmm_rw; rw [hs7_z_eq]; exact hzp4
  have hzr2 : zm_r.get (.xmm .mm2) = if (c1 || c2) then BitVec.allOnes 128 else 0#128 := by
    rw [hzmr]; xmm_rw; rw [hs7_z_eq, hzp4, hzp5]; cases c1 <;> cases c2 <;> decide
  have hzr3 : (zm_r.get (.xmm .mm3)).take 64 = R_or := by
    rw [hzmr]; xmm_rw; rw [take64_zeroExtend64_128, hgr5_14]
  clear hzmr
  refine step_mul_mont_stack_out (k := k + 114) ops.toAffineFieldOps hv (oa := 240) (ob := 672) (od := 336)
    (oabv := 240#64) (obbv := 672#64) (odbv := 336#64) rfl rfl rfl
    (hstep2 114 0) (hstep2 114 1) (hstep2 114 2) (hstep2 114 3) (hstep2 114 4)
    hZ2Z2c hX1c (by dsimp only; rw [hgr5_sp_bv]; ecancel using hm7) ?_
  intro U1 s8 hU1c hU1m _ hs8_sp _ _ hs8_df hs8_z hm8
  step_rsp hs8_sp_bv hs8_sp hgr5_sp_bv hm8
  refine step_mul_mont_stack_out (k := k + 119) ops.toAffineFieldOps hv (oa := 144) (ob := 816) (od := 384)
    (oabv := 144#64) (obbv := 816#64) (odbv := 384#64) rfl rfl rfl
    (hstep2 119 0) (hstep2 119 1) (hstep2 119 2) (hstep2 119 3) (hstep2 119 4)
    hZ1Z1c hX2c (by rw [hs8_sp_bv]; ecancel using hm8) ?_
  intro U2 s9 hU2c hU2m hU2_rl hs9_sp _ _ hs9_df hs9_z hm9
  step_rsp hs9_sp_bv hs9_sp hs8_sp_bv hm9
  refine step_sub_from_stack_out (k := k + 124) ops.toAffineFieldOps (ob := 336) (od := 96) (obbv := 336#64) (odbv := 96#64) rfl rfl
    (hstep2 124 0) (hstep2 124 1) (hstep2 124 2)
    hU2c hU1c hU2_rl (by rw [hs9_sp_bv]; ecancel using hm9) ?_
  intro H s10 hHc hHm hH_rl hs10_sp hs10_df hs10_z hm10
  step_rsp hs10_sp_bv hs10_sp hs9_sp_bv hm10
  have hs10_z_eq : s10.zmms = zm_r := by rw [hs10_z, hs9_z, hs8_z]
  have hs10_df_eq : s10.df = false := by
    rw [hs10_df, hs9_df, hs8_df, hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
  let H_or : BitVec 64 := H.l0 ||| H.l1 ||| H.l2 ||| H.l3 ||| H.l4 ||| H.l5
  have hH_l0 : s10.regs.get64 .r14 = H.l0 := by rw [← hH_rl]; rfl
  have hH_l1 : s10.regs.get64 .r15 = H.l1 := by rw [← hH_rl]; rfl
  have hH_l2 : s10.regs.get64 .r8  = H.l2 := by rw [← hH_rl]; rfl
  have hH_l3 : s10.regs.get64 .r9  = H.l3 := by rw [← hH_rl]; rfl
  have hH_l4 : s10.regs.get64 .r10 = H.l4 := by rw [← hH_rl]; rfl
  have hH_l5 : s10.regs.get64 .r11 = H.l5 := by rw [← hH_rl]; rfl
  refine step_or_r14 (hstep 127) hH_l0 hH_l1 fun gh1 _ hgh1_14 hgh1_o hgh1_sp _ => ?_; step_next
  refine step_or_r14 (hstep 128) hgh1_14 (by rw [hgh1_o .r8 (by decide), hH_l2])
    fun gh2 _ hgh2_14 hgh2_o hgh2_sp _ => ?_; step_next
  refine step_or_r14 (hstep 129) hgh2_14 (by rw [hgh2_o .r9 (by decide), hgh1_o .r9 (by decide), hH_l3])
    fun gh3 _ hgh3_14 hgh3_o hgh3_sp _ => ?_; step_next
  refine step_or_r14 (hstep 130) hgh3_14 (by rw [hgh3_o .r10 (by decide), hgh2_o .r10 (by decide), hgh1_o .r10 (by decide), hH_l4])
    fun gh4 _ hgh4_14 hgh4_o hgh4_sp _ => ?_; step_next
  refine step_or_r14 (hstep 131) hgh4_14 (by rw [hgh4_o .r11 (by decide), hgh3_o .r11 (by decide), hgh2_o .r11 (by decide), hgh1_o .r11 (by decide), hH_l5])
    fun gh5 _ hgh5_14 _ hgh5_sp _ => ?_; step_next
  refine step_movq_xmm_r64 (hstep 132) ?_; step_next
  refine step_movq_xmm_r64 (hstep 133) ?_; step_next
  refine step_or_r14 (hstep 134)
    (v14 := H_or) (vsrc := if (c1 || c2) then BitVec.allOnes 64 else 0#64)
    (by dsimp only; reg64_rw; exact hgh5_14)
    (by dsimp only; reg64_rw; rw [hs10_z_eq, hzr2]; cases (c1 || c2) <;> decide)
    fun g_br st_br _ hgbr_o hgbr_sp hzf_br => ?_; step_next
  have hgbr_sp_bv : g_br.rsp.toBitVec = sp_b := by
    rw [hgbr_sp]; dsimp only [Reg64s.set64]; rw [hgh5_sp, hgh4_sp, hgh3_sp, hgh2_sp, hgh1_sp]; exact hs10_sp_bv
  have hgbr_9 : g_br.get64 .r9 = R_or := by
    rw [hgbr_o .r9 (by decide)]; dsimp only; rw [get64_set64_self, hs10_z_eq, hzr3]
  refine step_byte_0x3e (hstep 135) ?_; step_next
  have hzf_br' : st_br.zf = decide (H_or = 0#64 ∧ (c1 || c2) = false) := by
    rw [hzf_br]
    cases (c1 || c2)
    · rw [Bool.eq_iff_iff]; simp
    · simp only [↓reduceIte, BitVec.or_allOnes, Bool.true_eq_false, and_false, decide_false]; decide
  have hU1m' : U1.toFpMont = raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) := by
    rw [hU1m, hZ2Z2m]; ring
  have hS1m' : S1.toFpMont = raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)) := by
    rw [hS1m, hZ23m, hZ2Z2m]; ring
  have hHm' : H.toFpMont = raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) - U1.toFpMont := by
    rw [hHm, hU2m, hZ1Z1m]; ring
  have hRm' : R_v.toFpMont = raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) - S1.toFpMont := by
    rw [hRm, hS2m, hZ13m, hZ1Z1m]; ring
  by_cases hcond : H_or = 0#64 ∧ (c1 || c2) = false
  · refine step_jnz_fallthrough (hstep 136) (by rw [hzf_br', decide_eq_true_eq]; exact hcond) ?_; step_next
    have hHz : H = .zero := (EccAlgebra.limbs6_or64_eq_zero_iff H).mp hcond.1
    have hZ1nz_l : raw1.Z ≠ .zero := by
      have hc1f := (Bool.or_eq_false_iff.mp hcond.2).1
      exact of_decide_eq_false hc1f
    have hZ2nz_l : raw2.Z ≠ .zero := by
      have hc2f := (Bool.or_eq_false_iff.mp hcond.2).2
      exact of_decide_eq_false hc2f
    have hZ1nz : raw1.Z.toFpMont ≠ 0 := fun h => hZ1nz_l ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hZ1c).mp h)
    have hZ2nz : raw2.Z.toFpMont ≠ 0 := fun h => hZ2nz_l ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hZ2c).mp h)
    have hH0_fp : raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
        raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) = 0 := by
      rw [← hU1m', ← hHm', (EccAlgebra.limbs6_toFpMont_eq_zero_iff hHc).mpr hHz]
    have hm10_owned := limbs6_to_owned48_5 (a1 := sp_b + 96#64) (a2 := sp_b + 144#64) (a3 := sp_b + 192#64) (a4 := sp_b + 240#64) (a5 := sp_b + 288#64) (by ecancel using hm10)
    have hm10_owned := limbs6_to_owned48_5 (a1 := sp_b + 336#64) (a2 := sp_b + 384#64) (a3 := sp_b + 432#64) (a4 := sp_b + 480#64) (a5 := sp_b + 528#64) (by ecancel using hm10_owned)
    have hm10_owned := limbs6_to_owned48_5 (a1 := sp_b + 576#64) (a2 := sp_b + 624#64) (a3 := sp_b + 672#64) (a4 := sp_b + 720#64) (a5 := sp_b + 768#64) (by ecancel using hm10_owned)
    have hm10_owned := limbs6_to_owned48 (a := sp_b + 816#64) (by ecancel using hm10_owned)
    have hm10_owned := limbs6_to_owned48 (a := sp_b + 864#64) (by ecancel using hm10_owned)
    have hm10_owned := limbs6_to_owned48 (a := sp_b + 912#64) (by ecancel using hm10_owned)
    refine step_test_rr (hstep 137) ?_; intro st_t hzf_t2; step_next
    have hzf_r : st_t.zf = decide (R_or = 0#64) := by
      rw [hzf_t2, hgbr_9, BitVec.and_self, Bool.eq_iff_iff]; simp
    by_cases hR0 : R_or = 0#64
    · have hRz : R_v = .zero := (EccAlgebra.limbs6_or64_eq_zero_iff R_v).mp hR0
      have hR0_fp : raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) -
          raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)) = 0 := by
        rw [← hS1m', ← hRm', (EccAlgebra.limbs6_toFpMont_eq_zero_iff hRc).mpr hRz]
      have hPQ : P = Q := EccAlgebra.point_add_eq_of_H_R_zero hrep1 hrep2 hZ1nz hZ2nz hH0_fp hR0_fp
      refine step_jz_taken (hstep 138) hl_dbl' (by rw [hzf_r, decide_eq_true_eq]; exact hR0) ?_
      refine step_label (hstep 152) ?_; step_next
      refine step_movq_xmm_r64 (hstep 153) ?_; step_next
      refine step_movq_xmm_r64 (hstep 154) ?_; step_next
      refine step_add_ri (hstep 155) ?_; intro _; step_next
      refine step_jmp_lbl (hstep 156) hl_dsh' ?_
      let sp_d := sp - 392#64
      have hrsp_d : sp_b + 624#64 = sp_d := by dsimp only [sp_b, sp_d]; bv_omega
      have halign_d : sp_d.toNat % 16 = 0 := aligned16_of_sub (n := 392) haligned (by decide) (by decide)
      have hm_dbl : s10.dmem =⋆ RetCell ra sp ⋆
          Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
            t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ⋆
          Owned 8 (sp_d - 8#64) ⋆ Owned 48 sp_d ⋆ Owned 48 (sp_d + 48#64) ⋆
          Owned 48 (sp_d + 96#64) ⋆ Owned 48 (sp_d + 144#64) ⋆ Owned 48 (sp_d + 192#64) ⋆
          Owned 48 (sp_d + 240#64) ⋆ Owned 48 (sp_d + 288#64) ⋆
          LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          (Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d + 336#64) ⋆ P_io) := by
        have hsh (a b : BitVec 64) (h : 624#64 + b = a) : sp_b + a = sp_d + b := by
          rw [← h, ← BitVec.add_assoc, hrsp_d]
        rw [hrsp_d, hsh 672#64 48#64 rfl, hsh 720#64 96#64 rfl, hsh 768#64 144#64 rfl,
            hsh 816#64 192#64 rfl, hsh 864#64 240#64 rfl, hsh 912#64 288#64 rfl,
            hsh 960#64 336#64 rfl] at hm10_owned
        have h19 : s10.dmem =⋆
            (Owned 8 (sp_b - 8#64) ⋆ Owned 48 sp_b ⋆ Owned 48 (sp_b + 48#64) ⋆
             Owned 48 (sp_b + 96#64) ⋆ Owned 48 (sp_b + 144#64) ⋆ Owned 48 (sp_b + 192#64) ⋆
             Owned 48 (sp_b + 240#64) ⋆ Owned 48 (sp_b + 288#64) ⋆ Owned 48 (sp_b + 336#64) ⋆
             Owned 48 (sp_b + 384#64) ⋆ Owned 48 (sp_b + 432#64) ⋆ Owned 48 (sp_b + 480#64) ⋆
             Owned 48 (sp_b + 528#64) ⋆ Owned 48 (sp_b + 576#64)) ⋆
            (RetCell ra sp ⋆ Saved6At sp t.regs.rbp.toBitVec t.regs.rbx.toBitVec t.regs.r12.toBitVec
              t.regs.r13.toBitVec t.regs.r14.toBitVec t.regs.r15.toBitVec ⋆
             Owned 48 sp_d ⋆ Owned 48 (sp_d + 48#64) ⋆
             Owned 48 (sp_d + 96#64) ⋆ Owned 48 (sp_d + 144#64) ⋆ Owned 48 (sp_d + 192#64) ⋆
             Owned 48 (sp_d + 240#64) ⋆ Owned 48 (sp_d + 288#64) ⋆ Owned 8 (sp_d + 336#64) ⋆
             LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆ P_io) := by ecancel using hm10_owned
        rw [← owned624_add8_eq sp] at h19
        ecancel using h19
      have hsi_dbl (g : Reg64s) (v_rsp : BitVec 64) :
          (((g.set64 .rsi ((s10.zmms.get (.xmm .mm1)).take 64)).set64
            .rdi ((s10.zmms.get (.xmm .mm0)).take 64)).set64 .rsp v_rsp).rsi.toBitVec = t.regs.rsi.toBitVec := by
        dsimp_regs; rw [hs10_z_eq]; exact hzr1
      have hdi_dbl (g : Reg64s) (v_rsp : BitVec 64) :
          (((g.set64 .rsi ((s10.zmms.get (.xmm .mm1)).take 64)).set64
            .rdi ((s10.zmms.get (.xmm .mm0)).take 64)).set64 .rsp v_rsp).rdi.toBitVec = t.regs.rdi.toBitVec := by
        dsimp_regs; rw [hs10_z_eq]; exact hzr0
      have hrsp_dbl (g : Reg64s) (hg : g.rsp.toBitVec = sp_b) :
          (((g.set64 .rsi ((s10.zmms.get (.xmm .mm1)).take 64)).set64
            .rdi ((s10.zmms.get (.xmm .mm0)).take 64)).set64 .rsp
            (((g.set64 .rsi ((s10.zmms.get (.xmm .mm1)).take 64)).set64
              .rdi ((s10.zmms.get (.xmm .mm0)).take 64)).get64 .rsp + (624 : Int64).toBitVec)).rsp.toBitVec = sp_d := by
        dsimp_regs; rw [hg, show (624 : Int64).toBitVec = 624#64 from rfl]; exact hrsp_d
      refine eventually_weaken _ _ _ _ ?_
        (point_double_shortcut_core hk_dbl ops hv hrep1 (t0 := t) (ra := ra) (old := old)
          (P_io := Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d + 336#64) ⋆ P_io)
          (R_in := Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d + 336#64) ⋆ R_in1)
          (R_out := Owned 624 (sp_b - 8#64) ⋆ Owned 8 (sp_d + 336#64) ⋆ R_out)
          (hrsp_dbl _ hgbr_sp_bv) halign_d hs10_df_eq hm_dbl
          (by intro _ h; dsimp only; rw [hsi_dbl]
              have h' := sep_lift_right hp_in1 (by ecancel using h); ecancel using h')
          (by intro _ h; dsimp only; rw [hdi_dbl]
              have h' := sep_lift_right hp_out (by ecancel using h); ecancel using h'))
      rintro st ⟨hpc', res, hrep_2P, hrsp', hdf', hsaved', hm'⟩
      dsimp only at hm'; rw [hdi_dbl] at hm'
      refine ⟨hpc', res, by rwa [← hPQ], hrsp', hdf', hsaved', ?_⟩
      rw [reserve1024_eq_624_add_400 sp, reserve400_eq sp]
      dsimp only [sp, sp_b, sp_d]; ecancel using hm'
    · have hRnz_l : R_v ≠ .zero := fun h => hR0 ((EccAlgebra.limbs6_or64_eq_zero_iff R_v).mpr h)
      have hRnz_fp : raw2.Y.toFpMont * (raw1.Z.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont)) -
          raw1.Y.toFpMont * (raw2.Z.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont)) ≠ 0 := by
        rw [← hS1m', ← hRm']; exact fun h => hRnz_l ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hRc).mp h)
      have hPQ0 : P + Q = 0 := EccAlgebra.point_add_neg_of_H_zero_R_ne hrep1 hrep2 hZ1nz hZ2nz hH0_fp hRnz_fp
      refine step_jz_fallthrough (hstep 138) (by rw [hzf_r, decide_eq_false_iff_not]; exact hR0) ?_; step_next
      refine step_movq_xmm_r64 (hstep 139) ?_; step_next
      have hdi_z (g : Reg64s) :
          (g.set64 .rdi ((s10.zmms.get (.xmm .mm0)).take 64)).rdi.toBitVec = t.regs.rdi.toBitVec := by
        dsimp_regs; rw [hs10_z_eq]; exact hzr0
      have hm10_out := sep_lift_right hp_out (by ecancel using hm10_owned)
      refine step_zero_jac_rdi (k := k + 140)
        (hstep2 140 0) (hstep2 140 1) (hstep2 140 2) (hstep2 140 3) (hstep2 140 4)
        (hstep2 140 5) (hstep2 140 6) (hstep2 140 7) (hstep2 140 8) (hstep2 140 9)
        (by dsimp only; rw [hdi_z]; ecancel using hm10_out) ?_
      intro mz hmz; step_next
      dsimp only at hmz; rw [hdi_z] at hmz
      refine step_jmp_lbl (hstep 150) hl_done' ?_
      refine eventually_weaken _ _ _ _ ?_
        (point_add_done_core hk (t0 := t) (lpoly := lpoly) (llone := llone) (ra := ra) (res := .zero)
          hgbr_sp_bv hs10_df_eq (by dsimp only [sp, sp_b]; ecancel using hmz))
      rintro st ⟨hpc', hrsp', hdf', hsaved', hm'⟩
      refine ⟨hpc', .zero, ?_, hrsp', hdf', hsaved', by ecancel using hm'⟩
      rw [hPQ0]; exact jacobianRep_zero
  · refine step_jnz_taken (hstep 136) hl_proc' (by rw [hzf_br', decide_eq_false_iff_not]; exact hcond) ?_
    have hbr : raw1.Z = .zero ∨ raw2.Z = .zero ∨
        raw2.X.toFpMont * (raw1.Z.toFpMont * raw1.Z.toFpMont) -
        raw1.X.toFpMont * (raw2.Z.toFpMont * raw2.Z.toFpMont) ≠ 0 := by
      by_cases h1 : raw1.Z = .zero
      · exact Or.inl h1
      · by_cases h2 : raw2.Z = .zero
        · exact Or.inr (Or.inl h2)
        · right; right
          have hHne : H_or ≠ 0#64 := fun h => hcond ⟨h, by simp [c1, c2, h1, h2]⟩
          have hHnz : H ≠ .zero := fun h => hHne ((EccAlgebra.limbs6_or64_eq_zero_iff H).mpr h)
          rw [← hU1m', ← hHm']
          exact fun h => hHnz ((EccAlgebra.limbs6_toFpMont_eq_zero_iff hHc).mp h)
    have hm10_p := sep_lift_right hp_out (by ecancel using hm10)
    refine eventually_weaken _ _ _ _ ?_
      (point_add_proceed_core hk ops.toAffineFieldOps hv (t0 := t) (ra := ra)
        hrep1 hrep2 hbr hHc hRc hU1c hS1c hU1m' hS1m' hHm' hRm'
        hgbr_sp_bv halign_b hs10_df_eq
        (by rw [hs10_z_eq]; exact hzr0)
        (by rw [hs10_z_eq]; exact hzr5)
        (by rw [hs10_z_eq]; exact hzr4)
        (by ecancel using hm10_p))
    rintro st ⟨hpc', res, hrep', hrsp', hdf', hsaved', hm'⟩
    exact ⟨hpc', res, hrep', hrsp', hdf', hsaved', by ecancel using hm'⟩

private theorem point_add_spec_of_core {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {v : FieldVariant} {lp : PointAddLabels} {ld0 ld1 ld3 : Label}
    {lpoly llone : Int64}
    (hk     : (prog.drop k).take (pointAddProg v lp).length = pointAddProg v lp)
    (hk_dbl : (prog.drop k_dbl).take (pointDoubleProg v ld0 ld1 lp.dblShort ld3).length = pointDoubleProg v ld0 ld1 lp.dblShort ld3)
    (ops    : FieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop)
    (hl_proc : L.label? lp.proceed  = prog.toExecutable.labels.label? lp.proceed)
    (hl_dbl  : L.label? lp.double   = prog.toExecutable.labels.label? lp.double)
    (hl_done : L.label? lp.done     = prog.toExecutable.labels.label? lp.done)
    (hl_dsh  : L.label? lp.dblShort = prog.toExecutable.labels.label? lp.dblShort) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      lp.entry (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, hrep2, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core hk hk_dbl ops hv hrep1 hrep2 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (by intro _ h; ecancel using h) (by intro _ h; ecancel using h) (by intro _ h; ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

private theorem point_add_inplace_a_spec_of_core {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {v : FieldVariant} {lp : PointAddLabels} {ld0 ld1 ld3 : Label}
    {lpoly llone : Int64}
    (hk     : (prog.drop k).take (pointAddProg v lp).length = pointAddProg v lp)
    (hk_dbl : (prog.drop k_dbl).take (pointDoubleProg v ld0 ld1 lp.dblShort ld3).length = pointDoubleProg v ld0 ld1 lp.dblShort ld3)
    (ops    : FieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop)
    (hl_proc : L.label? lp.proceed  = prog.toExecutable.labels.label? lp.proceed)
    (hl_dbl  : L.label? lp.double   = prog.toExecutable.labels.label? lp.double)
    (hl_done : L.label? lp.done     = prog.toExecutable.labels.label? lp.done)
    (hl_dsh  : L.label? lp.dblShort = prog.toExecutable.labels.label? lp.dblShort) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t st)
      lp.entry (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, hrep2, heq, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core hk hk_dbl ops hv hrep1 hrep2 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rdi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R)
      (by intro _ h; rw [← heq]; ecancel using h) (by intro _ h; ecancel using h) (by intro _ h; ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

private theorem point_add_inplace_b_spec_of_core {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {v : FieldVariant} {lp : PointAddLabels} {ld0 ld1 ld3 : Label}
    {lpoly llone : Int64}
    (hk     : (prog.drop k).take (pointAddProg v lp).length = pointAddProg v lp)
    (hk_dbl : (prog.drop k_dbl).take (pointDoubleProg v ld0 ld1 lp.dblShort ld3).length = pointDoubleProg v ld0 ld1 lp.dblShort ld3)
    (ops    : FieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64) (R : DataMem → Prop)
    (hl_proc : L.label? lp.proceed  = prog.toExecutable.labels.label? lp.proceed)
    (hl_dbl  : L.label? lp.double   = prog.toExecutable.labels.label? lp.double)
    (hl_done : L.label? lp.done     = prog.toExecutable.labels.label? lp.done)
    (hl_dsh  : L.label? lp.dblShort = prog.toExecutable.labels.label? lp.dblShort) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      lp.entry (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, hrep2, heq, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core hk hk_dbl ops hv hrep1 hrep2 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec raw2 ⋆ R)
      (by intro _ h; ecancel using h) (by intro _ h; rw [← heq]; ecancel using h) (by intro _ h; ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

private theorem point_add_alias_ab_spec_of_core {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {v : FieldVariant} {lp : PointAddLabels} {ld0 ld1 ld3 : Label}
    {lpoly llone : Int64}
    (hk     : (prog.drop k).take (pointAddProg v lp).length = pointAddProg v lp)
    (hk_dbl : (prog.drop k_dbl).take (pointDoubleProg v ld0 ld1 lp.dblShort ld3).length = pointDoubleProg v ld0 ld1 lp.dblShort ld3)
    (ops    : FieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop)
    (hl_proc : L.label? lp.proceed  = prog.toExecutable.labels.label? lp.proceed)
    (hl_dbl  : L.label? lp.double   = prog.toExecutable.labels.label? lp.double)
    (hl_done : L.label? lp.done     = prog.toExecutable.labels.label? lp.done)
    (hl_dsh  : L.label? lp.dblShort = prog.toExecutable.labels.label? lp.dblShort) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      lp.entry (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, heq, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core hk hk_dbl ops hv hrep1 hrep1 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R)
      (by intro _ h; ecancel using h) (by intro _ h; rw [← heq]; ecancel using h) (by intro _ h; ecancel using h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

private theorem point_add_inplace_ab_spec_of_core {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {v : FieldVariant} {lp : PointAddLabels} {ld0 ld1 ld3 : Label}
    {lpoly llone : Int64}
    (hk     : (prog.drop k).take (pointAddProg v lp).length = pointAddProg v lp)
    (hk_dbl : (prog.drop k_dbl).take (pointDoubleProg v ld0 ld1 lp.dblShort ld3).length = pointDoubleProg v ld0 ld1 lp.dblShort ld3)
    (ops    : FieldOps (L := L) (prog := prog) v lpoly llone) (hv : ValidMulReg v)
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64) (R : DataMem → Prop)
    (hl_proc : L.label? lp.proceed  = prog.toExecutable.labels.label? lp.proceed)
    (hl_dbl  : L.label? lp.double   = prog.toExecutable.labels.label? lp.double)
    (hl_done : L.label? lp.done     = prog.toExecutable.labels.label? lp.done)
    (hl_dsh  : L.label? lp.dblShort = prog.toExecutable.labels.label? lp.dblShort) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      lp.entry (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L := by
  refine Kraken.CallSpec.of_label? (Kraken.label?_of_getElem? (getElem?_zero_of_slice hk rfl)) ?_
  rintro t ⟨hrep1, heq1, heq2, halign, hdf, hmem⟩
  refine eventually_weaken _ _ _ _ ?_
    (point_add_core hk hk_dbl ops hv hrep1 hrep1 halign hdf (by ecancel using hmem)
      (P_io := JacAt t.regs.rdi.toBitVec raw1 ⋆ R)
      (by intro _ h; rw [← heq1]; exact h) (by intro _ h; rw [← heq2]; exact h) (fun _ h => h)
      hl_proc hl_dbl hl_done hl_dsh)
  rintro st ⟨hpc, res, hrep, hrsp, hdf', hsaved, hm⟩
  exact ⟨hpc, res, hrep, hrsp, hdf', hsaved, by ecancel using hm⟩

theorem ecp_nistz384_point_add_nohw_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_nohw.length = AsmE.point_add_nohw)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_nohw.length = AsmE.point_double_nohw)
    (ops    : FieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsNohw.proceed  = prog.toExecutable.labels.label? pointAddLabelsNohw.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsNohw.double   = prog.toExecutable.labels.label? pointAddLabelsNohw.double   := by rfl)
    (hl_done : L.label? pointAddLabelsNohw.done     = prog.toExecutable.labels.label? pointAddLabelsNohw.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsNohw.dblShort = prog.toExecutable.labels.label? pointAddLabelsNohw.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_spec_of_core (pointAddProg_nohw_eq.symm ▸ hk) (pointDoubleProg_nohw_eq.symm ▸ hk_dbl)
    ops validMulReg_nohw raw1 raw2 old P Q ra R hl_proc hl_dbl hl_done hl_dsh

theorem ecp_nistz384_point_add_nohw_inplace_a_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_nohw.length = AsmE.point_add_nohw)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_nohw.length = AsmE.point_double_nohw)
    (ops    : FieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsNohw.proceed  = prog.toExecutable.labels.label? pointAddLabelsNohw.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsNohw.double   = prog.toExecutable.labels.label? pointAddLabelsNohw.double   := by rfl)
    (hl_done : L.label? pointAddLabelsNohw.done     = prog.toExecutable.labels.label? pointAddLabelsNohw.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsNohw.dblShort = prog.toExecutable.labels.label? pointAddLabelsNohw.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_inplace_a_spec_of_core (pointAddProg_nohw_eq.symm ▸ hk) (pointDoubleProg_nohw_eq.symm ▸ hk_dbl)
    ops validMulReg_nohw raw1 raw2 P Q ra R hl_proc hl_dbl hl_done hl_dsh

theorem ecp_nistz384_point_add_nohw_inplace_b_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_nohw.length = AsmE.point_add_nohw)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_nohw.length = AsmE.point_double_nohw)
    (ops    : FieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsNohw.proceed  = prog.toExecutable.labels.label? pointAddLabelsNohw.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsNohw.double   = prog.toExecutable.labels.label? pointAddLabelsNohw.double   := by rfl)
    (hl_done : L.label? pointAddLabelsNohw.done     = prog.toExecutable.labels.label? pointAddLabelsNohw.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsNohw.dblShort = prog.toExecutable.labels.label? pointAddLabelsNohw.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_inplace_b_spec_of_core (pointAddProg_nohw_eq.symm ▸ hk) (pointDoubleProg_nohw_eq.symm ▸ hk_dbl)
    ops validMulReg_nohw raw1 raw2 P Q ra R hl_proc hl_dbl hl_done hl_dsh

theorem ecp_nistz384_point_add_nohw_alias_ab_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_nohw.length = AsmE.point_add_nohw)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_nohw.length = AsmE.point_double_nohw)
    (ops    : FieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsNohw.proceed  = prog.toExecutable.labels.label? pointAddLabelsNohw.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsNohw.double   = prog.toExecutable.labels.label? pointAddLabelsNohw.double   := by rfl)
    (hl_done : L.label? pointAddLabelsNohw.done     = prog.toExecutable.labels.label? pointAddLabelsNohw.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsNohw.dblShort = prog.toExecutable.labels.label? pointAddLabelsNohw.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_alias_ab_spec_of_core (pointAddProg_nohw_eq.symm ▸ hk) (pointDoubleProg_nohw_eq.symm ▸ hk_dbl)
    ops validMulReg_nohw raw1 old P ra R hl_proc hl_dbl hl_done hl_dsh

theorem ecp_nistz384_point_add_nohw_inplace_ab_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_nohw.length = AsmE.point_add_nohw)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_nohw.length = AsmE.point_double_nohw)
    (ops    : FieldOps (L := L) (prog := prog) variantNohw lpoly llone)
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsNohw.proceed  = prog.toExecutable.labels.label? pointAddLabelsNohw.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsNohw.double   = prog.toExecutable.labels.label? pointAddLabelsNohw.double   := by rfl)
    (hl_done : L.label? pointAddLabelsNohw.done     = prog.toExecutable.labels.label? pointAddLabelsNohw.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsNohw.dblShort = prog.toExecutable.labels.label? pointAddLabelsNohw.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_nohw"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_inplace_ab_spec_of_core (pointAddProg_nohw_eq.symm ▸ hk) (pointDoubleProg_nohw_eq.symm ▸ hk_dbl)
    ops validMulReg_nohw raw1 P ra R hl_proc hl_dbl hl_done hl_dsh

theorem ecp_nistz384_point_add_adx_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_adx.length = AsmE.point_add_adx)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_adx.length = AsmE.point_double_adx)
    (ops    : FieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 raw2 old : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsAdx.proceed  = prog.toExecutable.labels.label? pointAddLabelsAdx.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsAdx.double   = prog.toExecutable.labels.label? pointAddLabelsAdx.double   := by rfl)
    (hl_done : L.label? pointAddLabelsAdx.done     = prog.toExecutable.labels.label? pointAddLabelsAdx.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsAdx.dblShort = prog.toExecutable.labels.label? pointAddLabelsAdx.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_spec_of_core (pointAddProg_adx_eq.symm ▸ hk) (pointDoubleProg_adx_eq.symm ▸ hk_dbl)
    ops validMulReg_adx raw1 raw2 old P Q ra R hl_proc hl_dbl hl_done hl_dsh

theorem ecp_nistz384_point_add_adx_inplace_a_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_adx.length = AsmE.point_add_adx)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_adx.length = AsmE.point_double_adx)
    (ops    : FieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsAdx.proceed  = prog.toExecutable.labels.label? pointAddLabelsAdx.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsAdx.double   = prog.toExecutable.labels.label? pointAddLabelsAdx.double   := by rfl)
    (hl_done : L.label? pointAddLabelsAdx.done     = prog.toExecutable.labels.label? pointAddLabelsAdx.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsAdx.dblShort = prog.toExecutable.labels.label? pointAddLabelsAdx.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rsi ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ JacAt t.regs.rdx.toBitVec raw2 ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_inplace_a_spec_of_core (pointAddProg_adx_eq.symm ▸ hk) (pointDoubleProg_adx_eq.symm ▸ hk_dbl)
    ops validMulReg_adx raw1 raw2 P Q ra R hl_proc hl_dbl hl_done hl_dsh

theorem ecp_nistz384_point_add_adx_inplace_b_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_adx.length = AsmE.point_add_adx)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_adx.length = AsmE.point_double_adx)
    (ops    : FieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 raw2 : RawJacobianPoint) (P Q : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsAdx.proceed  = prog.toExecutable.labels.label? pointAddLabelsAdx.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsAdx.double   = prog.toExecutable.labels.label? pointAddLabelsAdx.double   := by rfl)
    (hl_done : L.label? pointAddLabelsAdx.done     = prog.toExecutable.labels.label? pointAddLabelsAdx.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsAdx.dblShort = prog.toExecutable.labels.label? pointAddLabelsAdx.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ JacobianRep raw2 Q ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec raw2 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + Q) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_inplace_b_spec_of_core (pointAddProg_adx_eq.symm ▸ hk) (pointDoubleProg_adx_eq.symm ▸ hk_dbl)
    ops validMulReg_adx raw1 raw2 P Q ra R hl_proc hl_dbl hl_done hl_dsh

theorem ecp_nistz384_point_add_adx_alias_ab_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_adx.length = AsmE.point_add_adx)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_adx.length = AsmE.point_double_adx)
    (ops    : FieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 old : RawJacobianPoint) (P : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsAdx.proceed  = prog.toExecutable.labels.label? pointAddLabelsAdx.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsAdx.double   = prog.toExecutable.labels.label? pointAddLabelsAdx.double   := by rfl)
    (hl_done : L.label? pointAddLabelsAdx.done     = prog.toExecutable.labels.label? pointAddLabelsAdx.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsAdx.dblShort = prog.toExecutable.labels.label? pointAddLabelsAdx.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rsi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec old ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rsi.toBitVec raw1 ⋆ JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_alias_ab_spec_of_core (pointAddProg_adx_eq.symm ▸ hk) (pointDoubleProg_adx_eq.symm ▸ hk_dbl)
    ops validMulReg_adx raw1 old P ra R hl_proc hl_dbl hl_done hl_dsh

theorem ecp_nistz384_point_add_adx_inplace_ab_spec {L : Labels} {prog : Program} [WellFormedLayout prog]
    [Fact p.Prime] {k k_dbl : Nat} {lpoly llone : Int64}
    (hk     : (prog.drop k).take AsmE.point_add_adx.length = AsmE.point_add_adx)
    (hk_dbl : (prog.drop k_dbl).take AsmE.point_double_adx.length = AsmE.point_double_adx)
    (ops    : FieldOps (L := L) (prog := prog) variantAdx lpoly llone)
    (raw1 : RawJacobianPoint) (P : JacobianPoint) (ra : Int64)
    (R : DataMem → Prop)
    (hl_proc : L.label? pointAddLabelsAdx.proceed  = prog.toExecutable.labels.label? pointAddLabelsAdx.proceed  := by rfl)
    (hl_dbl  : L.label? pointAddLabelsAdx.double   = prog.toExecutable.labels.label? pointAddLabelsAdx.double   := by rfl)
    (hl_done : L.label? pointAddLabelsAdx.done     = prog.toExecutable.labels.label? pointAddLabelsAdx.done     := by rfl)
    (hl_dsh  : L.label? pointAddLabelsAdx.dblShort = prog.toExecutable.labels.label? pointAddLabelsAdx.dblShort := by rfl) :
    CallSpec prog ra
      (fun t => JacobianRep raw1 P ∧ t.regs.rdi = t.regs.rsi ∧ t.regs.rdi = t.regs.rdx ∧
        SysV.Call 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec raw1 ⋆ R) ra t)
      (fun t st => ∃ res : RawJacobianPoint,
        JacobianRep res (P + P) ∧
        SysV.Ret 1024 (LpolyAt lpoly.toBitVec ⋆ LONE_montAt llone.toBitVec ⋆
          JacAt t.regs.rdi.toBitVec res ⋆ R) ra t st)
      "ecp_nistz384_point_add_adx"
      (Kraken.Program.mem_labels_of_getElem? (getElem?_zero_of_slice hk rfl)) L :=
  point_add_inplace_ab_spec_of_core (pointAddProg_adx_eq.symm ▸ hk) (pointDoubleProg_adx_eq.symm ▸ hk_dbl)
    ops validMulReg_adx raw1 P ra R hl_proc hl_dbl hl_done hl_dsh

end P384.PointAdd
